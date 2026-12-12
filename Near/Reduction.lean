import Near.Rounding
import Near.Parity
import Near.Extreme
import Near.Fermat

namespace Near

theorem bot_le_top (l : Factors) : bot l ≤ top l := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons z l ih => exact Nat.mul_le_mul (Nat.sub_le _ _) ih

theorem vanish {f t : Factors} (hf : Valid f) (ht : Valid t)
    (he : sig f * top t = val f * bot t) : f = [] ∧ t = [] := by
  have h := Nat.mul_le_mul_left (sig f) (bot_le_top t)
  rw [he] at h
  have ef := eq_empty hf (Nat.le_of_mul_le_mul_right h (bot_pos ht))
  subst f
  simp only [show sig [] = 1 by rfl, show val [] = 1 by rfl, Nat.one_mul] at he
  refine ⟨rfl, ?_⟩
  cases t with
  | nil => rfl
  | cons z t =>
    have hpos := bot_pos (l := t) fun w hw => ht w (by simp [hw])
    have hz := (ht z (by simp)).1.1
    have hlt : bot (z::t) < top (z::t) :=
      Nat.mul_lt_mul_of_lt_of_le (by omega : z.1-1 < z.1)
        (bot_le_top t) (Nat.lt_of_lt_of_le hpos (bot_le_top t))
    exact False.elim ((Nat.ne_of_lt hlt) he.symm)

/-- A tall two-power cannot coexist with the frozen small quotient. -/
theorem exclude_fixed {k x D a : Nat} {f t r : Factors} (hD : 2 ≤ D) (lo : D ≤ x)
    (hg : Good ((2,a)::(f++(t++r)))) (hta : Tall k x ((2,a)::t)) (hr : Far k x r)
    (hd : D ∣ 2^a*(val f*(val t*val r)))
    (eq : geom 2 a * (sig f*(sig t*sig r))*D = 2^a*(val f*(val t*val r))*(2*D+1))
    (he : 2 * sig f * top t * D = val f * bot t * (2 * D + 1)) : False := by
  have ha : 0 < a := (hg.2 _ (List.mem_cons_self ..)).2
  have hr' : ∀ z ∈ r, D < z.1 := by
    intro z hz
    have := hr z hz
    unfold step at this
    omega
  obtain ⟨rfl,p,b,h,rfl,pD,ph,hh⟩ := extreme hD ha hg hd hr' he
  have hp : Prime p ∧ 0 < b := hg.2 (p,b) (by simp)
  have hgr : Good r :=
    ⟨(List.nodup_cons.mp (List.nodup_cons.mp hg.1).2).2,fun z hz => hg.2 z (by simp [hz])⟩
  have px : p ≤ x := (hta (p,b) (by simp)).1
  have ax : 2 * prec k x + x + 32 < 2^a := (hta _ (List.mem_cons_self ..)).2
  have ha' : h ≤ a := by
    apply Classical.byContradiction
    intro hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a ≤ h)
    omega
  have g2 : geom 2 a = 2^(a+1)-1 := by
    have := geom_id 2 a (by decide)
    rw [Nat.pow_succ]
    omega
  change geom 2 a * (1 * (geom p b * 1 * sig r)) * D =
    2^a * (1*(p^b * 1 * val r)) * (2*D+1) at eq
  simp only [Nat.one_mul, Nat.mul_one, ← pD] at eq
  have aux : (2^(a+1)-1) * geom p b * sig r * (p-1) = 2^(a+1)*p^(b+1)*val r := by
    rw [← g2, show p-1 = 2*D by omega, Nat.pow_succ,Nat.pow_succ]
    calc
      _ = (geom 2 a * (geom p b * sig r) * D)*2 := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl
  have lim := fermat_obstruction hp.1 ph hh ha' hp.2 (val_pos' hgr.2) (sigma_good hgr) aux
  rw [lim.2.1] at ax
  omega

theorem analyze {k x D : Nat} {f t r : Factors} (hx : 2 ≤ x) (hd : 2 ≤ D)
    (hg : Good (f++(t++r))) (hl : f.length+(t.length+r.length) ≤ k)
    (hs : Small x f) (ht : Tall k x t) (hr : Far k x r) (hD : Split k x D)
    (hdv : D ∣ val (f++(t++r)))
    (heq : sig (f++(t++r)) * D = val (f++(t++r)) * (2*D+1)) :
    (t = [] ∧ r = []) ∨
    (step k x < D ∧ f = [] ∧ ∃ a, t = [(2,a)] ∧ step k x < 2^a) := by
  have eq : sig f * (sig t * sig r) * D = val f * (val t * val r) * (2*D+1) := by
    simpa only [sig,val,List.map_append,List.prod_append] using heq
  have lim := freeze hx hd hg hl hs ht hr hD eq
  by_cases h2 : 2 ∈ t.map Prod.fst
  · obtain ⟨⟨p,a⟩,ha,hp⟩ := List.mem_map.mp h2
    change p = 2 at hp
    subst p
    let w := t.erase (2,a)
    have perm : t.Perm ((2,a)::w) := List.perm_cons_erase ha
    have hp' : (f++(t++r)).Perm ((2,a)::(f++(w++r))) :=
      ((perm.append_right r).append_left f).trans List.perm_middle
    obtain ⟨hg',he,hsig⟩ := perm_info hp' hg
    rw [he] at hdv heq
    rw [hsig] at heq
    have hta : Tall k x ((2,a)::w) := fun z hz => ht z (perm.mem_iff.mpr hz)
    have nt : top t = 2*top w := prod_perm (perm.map Prod.fst)
    have dt : bot t = bot w := by
      have h : bot t = (2-1)*bot w := prod_perm (perm.map fun z : Nat × Nat => z.1 - 1)
      simpa using h
    rw [nt,dt,Nat.mul_left_comm (sig f) 2,← Nat.mul_assoc 2] at lim
    rcases lim with ⟨lo,h⟩ | ⟨hi,h⟩
    · exfalso
      apply exclude_fixed hd lo hg' hta hr _ _ h
      · simpa only [val,List.map_append,List.prod_append,List.map_cons,List.prod_cons] using hdv
      · simpa only [val,sig,List.map_append,List.prod_append,List.map_cons,List.prod_cons] using heq
    · rw [Nat.mul_assoc 2, Nat.mul_comm _ 2] at h
      have hf : Valid f := fun z hz => hg.2 z (by simp [hz])
      have hw : Valid w := fun z hz => hg'.2 z (by simp [hz])
      obtain ⟨ef,ew⟩ := vanish hf hw (Nat.mul_left_cancel (by decide : 0 < 2) h)
      rw [ew] at perm
      exact Or.inr ⟨hi, ef, a, List.perm_singleton.mp perm, (ht _ ha).2⟩
  · have hn : 2 ∉ r.map Prod.fst := by
      intro hm
      obtain ⟨z,hz,hp⟩ := List.mem_map.mp hm
      have := hr z hz
      unfold step at this
      omega
    exact Or.inl (odd_case hd hg h2 hn eq (lim.imp And.right And.right))


/-- A redundant proper divisor d witnesses near-perfection. -/
def Witness (n d : Nat) := 0 < d ∧ d < n ∧ d ∣ n ∧ IsSigma n (2*n+d)

theorem witness_ratio {n d : Nat} (h : Witness n d) :
    2 ≤ n/d ∧ n/d ∣ n ∧ (2*n+d) * (n/d) = n*(2*(n/d)+1) := by
  obtain ⟨hd,hl,hdv,_⟩ := h
  have e := Nat.mul_div_cancel' hdv
  have hh : 2 ≤ n/d := by
    apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul_left d (by omega : n/d ≤ 1)
    omega
  refine ⟨hh, ⟨d, by rw [Nat.mul_comm]; exact e.symm⟩, ?_⟩
  rw [Nat.add_mul,e,Nat.mul_add n,Nat.mul_one,Nat.mul_comm 2 n,Nat.mul_assoc]

/-- Beyond an explicit bound, D and the full two-part exceed B and
all odd prime divisors exceed B. -/
theorem escape (k B : Nat) {n d : Nat} (h : Witness n d) (hk : OmegaLE n k)
    (hn : cap k B < n) :
    B < n/d ∧ (∃ a : Nat, B < 2^a ∧ 2^a ∣ n) ∧
    ∀ p : Nat, Prime p → p ∣ n → p ≠ 2 → B < p := by
  have hn0 := Nat.lt_trans h.1 h.2.1
  obtain ⟨l,hg,hl,hval,hsig⟩ := factor hn0 h.2.2.2 hk
  obtain ⟨hd,hdv,eq⟩ := witness_ratio h
  let L := n/d :: (l.map Prod.fst ++ l.map (fun z => z.1 ^ z.2))
  obtain ⟨x,hx,hu,hs⟩ := hole k (B+2) (2*k+1) L (by simp [L]; omega)
  have hD := hs (n/d) (by simp [L])
  obtain ⟨f,t,r,perm,hf,ht,hr⟩ := group_factors (k := k) (x := x) l (by
    intro z hz
    constructor
    · exact hs _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hz)))
    · exact hs _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hz))))
  obtain ⟨good,hv,hsg⟩ := perm_info perm hg
  have v := hval.symm.trans hv
  have s := hsig.symm.trans hsg
  have len : f.length+(t.length+r.length) ≤ k := by
    rw [perm.length_eq, List.length_append,List.length_append] at hl
    exact hl
  have res := analyze (by omega) hd good len hf ht hr hD (by rw [← v]; exact hdv)
    (by rw [← s,← v,eq])
  rcases res with ⟨rfl,rfl⟩ | ⟨hi,rfl,a,rfl,ha⟩
  · simp only [List.append_nil] at v
    have bound : n ≤ cap k B := by
      rw [v]
      exact Nat.le_trans (bound_product hf)
        (Nat.le_trans (Nat.pow_le_pow_left hu _) (Nat.pow_le_pow_right (by omega) (by omega)))
    exact False.elim (Nat.not_le_of_lt hn bound)
  · unfold step at hi ha
    refine ⟨by omega, ⟨a,by omega,⟨val r,v⟩⟩, ?_⟩
    intro p hp hpn hne
    have hpr := divides_mem good hp (show p ∣ val ([] ++ ([(2,a)] ++ r)) by rw [← v]; exact hpn)
    have hm : p ∈ r.map Prod.fst := (List.mem_cons.mp hpr).resolve_left hne
    obtain ⟨z,hz,hzp⟩ := List.mem_map.mp hm
    have := hr z hz
    unfold step at this
    omega

end Near
