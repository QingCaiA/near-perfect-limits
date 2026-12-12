import Near.Arithmetic
import Near.Fermat

/-!
The Fermat-prime case with no restriction on the number of prime divisors.

For p = 2^h + 1 prime, h ≥ 2, impose p ∣ n and σ(n)/n = 2p/(p−1).
Extract the full powers of 2 and p. Parity first gives v₂(n) ≥ h−1.
The boundary v₂(n) = h−1 fails by a three-divisor lower bound.
The larger exponents are covered by `fermat_obstruction`.

The equivalences below reduce the remaining case to the abundancy index
1000/961. They leave the existence of a positive integer of that index open.
-/

namespace Near

private theorem twoP : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro x y h
  have := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at this
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hx)
  rw [hx, Nat.one_mul, Nat.mod_mod] at this
  exact Or.inr (Nat.dvd_of_mod_eq_zero this)

private theorem split_sum {l : List Nat} {x : Nat} (h : x ∈ l) :
    l.sum = x + (l.erase x).sum := by
  have hm := List.perm_cons_erase h
  suffices aux : ∀ a b : List Nat, a.Perm b → a.sum = b.sum from
    aux _ _ hm
  intro a b p
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem residual_rough {u s : Nat} (hu : 0 < u)
    (hs : IsSigma u s) (he : 961*s = 1000*u) :
    ∀ t : Nat, 2 ≤ t → t ≤ 24 → ¬t ∣ u := by
  rintro t hlo hhi ⟨w, rfl⟩
  have hw : 0 < w := by
    apply Classical.byContradiction
    intro hn
    rw [Nat.eq_zero_of_not_pos hn, Nat.mul_zero] at hu
    omega
  obtain ⟨ds, _, hm, hsum⟩ := hs
  have lt : w < t*w := by simpa using Nat.mul_lt_mul_of_pos_right hlo hw
  have h₁ : w ∈ ds := (hm _).mpr (Nat.dvd_mul_left _ _)
  have h₂ : t*w ∈ ds := (hm _).mpr (Nat.dvd_refl _)
  have h₂' := (List.mem_erase_of_ne (show t*w ≠ w by omega)).mpr h₂
  rw [split_sum h₁, split_sum h₂'] at hsum
  have := Nat.mul_le_mul_right w hhi
  omega

private theorem coprime_power_factor {p x y m : Nat} (hp : Prime p)
    (hx : ¬ p ∣ x) (hd : p^m ∣ x*y) : p^m ∣ y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ'] at hd
    obtain ⟨z, rfl⟩ := (hp.2 x y (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)).resolve_left hx
    rw [Nat.mul_left_comm x] at hd
    have := hp.1
    rw [Nat.pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih (Nat.dvd_of_mul_dvd_mul_left (by omega) hd))

/-- At a + 1 = h, put A = p − 2 and B = σ(p^b). The putative solution
would have u = A B y and σ(u) = u + B y + y, yet A y is a distinct divisor
larger than y and smaller than B y. -/
private theorem lowest_layer {a b p u s : Nat}
    (hp : Prime p) (hp5 : 5 ≤ p) (ha : p = 2^(a+1)+1)
    (hb : 0 < b) (hu : 0 < u) (hs : IsSigma u s)
    (eq : (2^(a+1)-1) * geom p b * s * (p-1) = 2^(a+1)*p^(b+1)*u) : False := by
  let A := 2^(a+1)-1
  let B := geom p b
  have hA : 1 < A ∧ A+2=p := by unfold A; omega
  have hB : p < B := by
    exact Nat.lt_of_le_of_lt (Nat.le_pow hb) (geom_gt p b hb)
  have hAB : A < B := by omega
  have eq₁ : A*B*s = p^(b+1)*u := by
    apply Nat.mul_right_cancel (Nat.two_pow_pos (a+1))
    rw [show A*B*s*2^(a+1) = A*B*s*(p-1) by rw [show p-1=2^(a+1) by omega]]
    change A*B*s*(p-1) = _ at eq
    rw [eq]
    ac_rfl
  have hid : p^(b+1) = B*(p-1)+1 := by rw [Nat.pow_succ]; exact (geom_id p b hp.1).symm
  have hpB : ¬p ∣ B := by
    intro d
    have d₁ : p ∣ B*(p-1)+1 := by rw [← hid]; exact head_dvd (by omega)
    have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd d _)).mpr d₁)
    omega
  have hpAB : ¬p ∣ A*B := fun hd => hpB ((hp.2 A B hd).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hd : p^(b+1) ∣ A*B*s := by rw [eq₁]; exact Nat.dvd_mul_right _ _
  obtain ⟨y, rfl⟩ := coprime_power_factor hp hpAB hd
  rw [Nat.mul_left_comm (A*B)] at eq₁
  have eu := Nat.mul_left_cancel (Nat.pow_pos (by omega : 0 < p)) eq₁
  subst u
  have hy : 0 < y := by
    apply Classical.byContradiction
    intro hn
    rw [Nat.eq_zero_of_not_pos hn, Nat.mul_zero] at hu
    omega
  have l₁ : y < A*y := by simpa using Nat.mul_lt_mul_of_pos_right hA.1 hy
  have l₂ : A*y < B*y := Nat.mul_lt_mul_of_pos_right hAB hy
  have l₃ : B*y < A*B*y := by
    rw [Nat.mul_comm A B, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left l₁ (by omega)
  obtain ⟨ds, _, hm, hs⟩ := hs
  have h₁ := (hm (A*y)).mpr ⟨B, by ac_rfl⟩
  have h₂ := (List.mem_erase_of_ne (show B*y ≠ A*y by omega)).mpr
    ((hm (B*y)).mpr ⟨A, by ac_rfl⟩)
  have h₃ := (List.mem_erase_of_ne (show A*B*y ≠ B*y by omega)).mpr
    ((List.mem_erase_of_ne (show A*B*y ≠ A*y by omega)).mpr ((hm _).mpr (Nat.dvd_refl _)))
  have e : p^(b+1)*y = A*B*y + B*y + y := by
    rw [hid, show p-1 = A+1 by omega]
    grind
  rw [split_sum h₁, split_sum h₂, split_sum h₃, e] at hs
  omega

private theorem ratio_forward {p h n s : Nat}
    (hp : Prime p) (ph : p = 2^h+1) (hh : 2 ≤ h)
    (hn : 0 < n) (hs : IsSigma n s)
    (hd : p ∣ n) (eq : (p-1)*s=2*p*n) :
    p=5 ∧ ∃ u t : Nat, n=400*u ∧ IsSigma u t ∧ 961*t=1000*u := by
  have hp5 : 5 ≤ p := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hh
    omega
  obtain ⟨a,m,rfl,hm,hm₂⟩ := extract_power twoP hn
  have hpdm := (hp.2 _ _ hd).resolve_left
    (fun h => Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega) (prime_of_power hp h))
  obtain ⟨b,u,rfl,hu,hpu⟩ := extract_power hp hm
  have hb : 0 < b := by
    cases b with
    | zero => simp at hpdm; exact False.elim (hpu hpdm)
    | succ => omega
  obtain ⟨t,ht⟩ := sigma_exists hu
  have hsig := hs.unique (sigma_mul_power a twoP hm₂ (sigma_mul_power b hp hpu ht))
  have ha₂ : geom 2 a = 2^(a+1)-1 := by
    have := geom_id 2 a (by decide)
    rw [Nat.pow_succ]
    omega
  rw [ha₂] at hsig
  have he : (2^(a+1)-1) * geom p b * t * (p-1) = 2^(a+1)*p^(b+1)*u := by
    rw [Nat.mul_assoc (2^(a+1)-1), ← hsig, Nat.mul_comm, eq]
    rw [Nat.pow_succ, Nat.pow_succ]
    ac_rfl
  have hodd : ¬ 2 ∣ p^(b+1)*u := by
    intro hx
    rcases twoP.2 _ _ hx with hh₁ | hh₂
    · have h₂ : 2 ∣ 2^h := head_dvd (by omega)
      have := prime_of_power twoP hh₁
      omega
    · exact hm₂ (Nat.dvd_mul_left_of_dvd hh₂ _)
  have hle : h ≤ a+1 := by
    apply Classical.byContradiction
    intro hl
    have hd' : 2^(a+1)*2 ∣ 2^(a+1)*(p^(b+1)*u) := by
      rw [← Nat.mul_assoc, ← he, ← Nat.pow_succ]
      exact Nat.dvd_mul_left_of_dvd
        (show 2^(a+1+1) ∣ p-1 by rw [ph, Nat.add_sub_cancel]; exact Nat.pow_dvd_pow _ (by omega)) _
    exact hodd (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) hd')
  have ha : h ≤ a := by
    by_cases hlt : h ≤ a
    · exact hlt
    have ph' : p = 2^(a+1)+1 := by rw [← show h = a+1 by omega]; exact ph
    exact False.elim (lowest_layer hp hp5 ph' hb hu ht he)
  obtain ⟨h₅, h₄, h₂, _⟩ := fermat_obstruction hp ph hh ha hb hu ht he
  refine ⟨h₅, u, t, ?_, ht, ?_⟩
  · rw [h₅, h₄, h₂, ← Nat.mul_assoc]
  · rw [h₅, h₄, h₂] at he
    change 31 * 31 * t * 4 = 32 * 125 * u at he
    omega

/-- An exact reduction for the ratio 2p/(p−1), assuming p divides n.
The residual equation automatically excludes the factors 2 and 5 in u. -/
theorem fermat_ratio_iff {p h n s : Nat}
    (hp : Prime p) (ph : p = 2^h+1) (hh : 2 ≤ h)
    (hn : 0 < n) (hs : IsSigma n s) :
    (p ∣ n ∧ (p-1)*s = 2*p*n) ↔
    (p=5 ∧ ∃ u t : Nat, n=400*u ∧ IsSigma u t ∧ 961*t=1000*u) := by
  constructor
  · rintro ⟨hd,eq⟩
    exact ratio_forward hp ph hh hn hs hd eq
  · rintro ⟨h₅, u, t, rfl, ht, he⟩
    rw [h₅] at hp ⊢
    have hu : 0 < u := by omega
    have hr := residual_rough hu ht he
    have hodd : ¬2 ∣ 5^2 * u := by
      intro hd
      exact hr 2 (by decide) (by decide) ((twoP.2 _ _ hd).resolve_left (by decide))
    rw [show 400*u = 2^4 * (5^2 * u) by rw [← Nat.mul_assoc]] at hs
    have hst := hs.unique (sigma_mul_power 4 twoP hodd
      (sigma_mul_power 2 hp (hr 5 (by decide) (by decide)) ht))
    change s = 31 * (31*t) at hst
    constructor
    · exact Nat.dvd_mul_right_of_dvd (show 5 ∣ 400 by decide) u
    · rw [hst, ← Nat.mul_assoc 31, show 31 * 31 = 961 by decide, he, ← Nat.mul_assoc, ← Nat.mul_assoc]

/-- The same reduction for a specified redundant divisor d with n/d = (p−1)/2.
The right side determines both n and d and also suffices for near-perfection. -/
theorem fermat_near_iff {p h n s d : Nat}
    (hp : Prime p) (ph : p = 2^h+1) (hh : 2 ≤ h)
    (hn : 0 < n) (hs : IsSigma n s) :
    (p ∣ n ∧ 0 < d ∧ d < n ∧ d ∣ n ∧ s = 2*n+d ∧ (p-1)*d = 2*n) ↔
    (p=5 ∧ ∃ u t : Nat, n=400*u ∧ d=200*u ∧ IsSigma u t ∧ 961*t=1000*u) := by
  constructor
  · rintro ⟨hd, _, _, _, he, hq⟩
    have hratio : (p-1)*s=2*p*n := by
      rw [he, Nat.mul_add, hq, show 2*p*n = p*(2*n) by ac_rfl]
      have hp2 := hp.1
      rw [← Nat.succ_mul, show (p-1).succ=p by omega]
    obtain ⟨h₅, u, t, hnu, ht, eq⟩ :=
      (fermat_ratio_iff hp ph hh hn hs).mp ⟨hd, hratio⟩
    rw [h₅] at hq
    exact ⟨h₅,u,t,hnu,by omega,ht,eq⟩
  · rintro ⟨h₅,u,t,hnu,hdu,ht,eq⟩
    obtain ⟨hd,hr⟩ := (fermat_ratio_iff hp ph hh hn hs).mpr ⟨h₅,u,t,hnu,ht,eq⟩
    rw [h₅] at hr
    refine ⟨hd, by omega, by omega, ⟨2,by omega⟩,by omega,?_⟩
    rw [h₅]
    omega

private theorem prime31 : Prime 31 := by
  obtain ⟨p,hp,hd⟩ := prime_factor (show 2 ≤ 31 by decide)
  have := Nat.le_of_dvd (by decide) hd
  by_cases h : p = 31
  · exact h ▸ hp
  have no : ∀ i : Fin 31, 2 ≤ i.val → ¬i.val ∣ 31 := by decide
  exact False.elim (no ⟨p,by omega⟩ hp.1 hd)

private theorem period_div {e m r : Nat} (h : 31^r % (30*m) = 1)
    (hd : r ∣ e+1) (hm : 2 ≤ m) : m ∣ geom 31 e := by
  obtain ⟨w,hw⟩ := hd
  have he : 31^(e+1) % (30*m) = 1 := by
    rw [hw, Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  have hid : 31^(e+1) = 30 * geom 31 e + 1 := by
    rw [Nat.pow_succ, ← geom_id 31 e (by decide), Nat.mul_comm]
  rw [hid] at he
  have hm' := Nat.div_add_mod (30 * geom 31 e + 1) (30*m)
  rw [he] at hm'
  obtain ⟨v,hv⟩ : 30*m ∣ 30 * geom 31 e := ⟨_, (Nat.add_right_cancel hm').symm⟩
  rw [Nat.mul_assoc] at hv
  exact ⟨v,Nat.mul_left_cancel (by decide) hv⟩

/-- The residual equation requires a large power of 31. Its exponent plus
one has none of the factors 2, 3, 5 and 11. The corresponding forbidden
divisors of σ(31^e) are 32, 3, 11 and 23, respectively. -/
theorem residual_constraints {u t : Nat} (hu : 0 < u) (ht : IsSigma u t)
    (he : 961*t = 1000*u) :
    (∀ d : Nat, 2 ≤ d → d ≤ 24 → ¬d ∣ u) ∧
    ∃ e v : Nat, u = 31^e*v ∧ ¬31 ∣ v ∧ 6 ≤ e ∧
      ¬ 2 ∣ e+1 ∧ ¬ 3 ∣ e+1 ∧ ¬ 5 ∣ e+1 ∧ ¬ 11 ∣ e+1 := by
  have hr := residual_rough hu ht he
  refine ⟨hr, ?_⟩
  obtain ⟨e,v,hv,hvpos,hvnd⟩ := extract_power prime31 hu
  obtain ⟨s,hs⟩ := sigma_exists hvpos
  have hst : t = geom 31 e*s := IsSigma.unique (hv ▸ ht) (sigma_mul_power e prime31 hvnd hs)
  have hu31 : 31 ∣ u := by
    have hd : 31 ∣ 1000*u := by rw [← he]; exact Nat.dvd_mul_right_of_dvd (by decide) _
    exact (prime31.2 _ _ hd).resolve_left (by decide)
  have he₀ : e ≠ 0 := by
    intro h
    rw [h, Nat.pow_zero, Nat.one_mul] at hv
    exact hvnd (hv ▸ hu31)
  have no : ∀ m r : Nat, 2 ≤ m → m ≤ 24 → m.Coprime 1000 →
      31^r % (30*m) = 1 → ¬ r ∣ e+1 := by
    intro m r hm hmb c hp h
    apply hr m hm hmb
    apply c.dvd_of_dvd_mul_left
    rw [← he, hst]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (period_div hp h hm) _) _
  have h₂ : ¬ 2 ∣ e+1 := by
    intro hd
    have h32 : 32 ∣ 1000*u := by
      rw [← he, hst]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (period_div (by decide) hd
        (show 2 ≤ 32 by decide)) _) _
    have heven : ∀ x : Nat, 32 ∣ 1000*x → 2 ∣ x := by
      intro x hx
      have h : 4 ∣ 125*x := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8)
        (by rw [← Nat.mul_assoc]; exact hx)
      exact (twoP.2 _ _ (Nat.dvd_trans (show 2 ∣ 4 by decide) h)).resolve_left (by decide)
    exact hr 2 (by decide) (by decide) (heven _ h32)
  have h₃ := no 3 3 (by decide) (by decide) (by decide) (by decide)
  have h₅ := no 11 5 (by decide) (by decide) (by decide) (by decide)
  have h₁₁ := no 23 11 (by decide) (by decide) (by decide) (by decide)
  refine ⟨e,v,hv,hvnd,?_,h₂,h₃,h₅,h₁₁⟩
  rcases (show e = 2 ∨ e = 4 ∨ 6 ≤ e by clear he hst hv; omega) with h|h|h
  · exact False.elim (h₃ (by rw [h]; decide))
  · exact False.elim (h₅ (by rw [h]; decide))
  · exact h

end Near
