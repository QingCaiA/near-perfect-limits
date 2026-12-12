import Near.Arithmetic
import Near.Gap

/-!
In the limiting equality, take the largest prime contributing a limiting
factor. Its occurrence on the left cannot be absorbed by any smaller
predecessor on the right. Equality then leaves no room for other factors.
-/

namespace Near

private theorem prime_two_aux : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro x y h
  simp only [Nat.dvd_iff_mod_eq_zero] at *
  rw [Nat.mul_mod] at h
  by_cases hx : x % 2 = 0
  · exact Or.inl hx
  rw [show x % 2 = 1 by omega, Nat.one_mul, Nat.mod_mod] at h
  exact Or.inr h

private theorem product_bounds {l : Factors} (h : Valid l)
    (lower upper : Nat × Nat → Nat)
    (step : ∀ z : Nat × Nat, Prime z.1 → 0 < z.2 →
      0 < lower z ∧ lower z < upper z) :
    0 < (l.map lower).prod ∧ (l.map lower).prod ≤ (l.map upper).prod ∧
    ((l.map lower).prod = (l.map upper).prod → l = []) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    obtain ⟨hpos, hle, _⟩ := ih (fun w hw => h w (List.mem_cons_of_mem z hw))
    obtain ⟨hp, he⟩ := h z (by simp)
    obtain ⟨h0, hlt⟩ := step z hp he
    have hstrict := Nat.mul_lt_mul_of_lt_of_le hlt hle (Nat.lt_of_lt_of_le hpos hle)
    simp only [List.map_cons, List.prod_cons]
    exact ⟨Nat.mul_pos h0 hpos, Nat.le_of_lt hstrict,
      fun heq => False.elim (Nat.ne_of_lt hstrict heq)⟩

private theorem no_bot {p : Nat} {t : Factors} (hp : Prime p) (ht : Valid t)
    (hmax : ∀ z ∈ t, z.1 ≤ p) : ¬p ∣ bot t := by
  induction t with
  | nil =>
    intro hd
    have := Nat.dvd_one.mp hd
    have := hp.1
    omega
  | cons z t ih =>
    intro hd
    rcases hp.2 (z.1 - 1) (bot t) hd with hd | hd
    · have := (ht z (by simp)).1.1
      have := hmax z (by simp)
      have := Nat.le_of_dvd (by omega) hd
      omega
    · exact ih (fun w hw => ht w (List.mem_cons_of_mem z hw))
        (fun w hw => hmax w (List.mem_cons_of_mem z hw)) hd

private theorem peak_split {t : Factors} (hne : t ≠ []) (ht : Valid t) :
    ∃ (p b : Nat) (u : Factors), p ∈ t.map Prod.fst ∧ Prime p ∧
      ¬p ∣ bot t ∧ Valid u ∧ top t = p * top u ∧ bot t = (p - 1) * bot u ∧
      (u = [] → t = [(p,b)]) := by
  have hne' : t.map Prod.fst ≠ [] := by simpa
  let p := (t.map Prod.fst).max hne'
  have hm : p ∈ t.map Prod.fst := List.max_mem hne'
  have hmax : ∀ z ∈ t, z.1 ≤ p := by
    intro z hz
    exact List.le_max_of_mem (List.mem_map.mpr ⟨z, hz, rfl⟩ :
      z.1 ∈ t.map Prod.fst)
  obtain ⟨⟨q,b⟩, hqb, hqp⟩ := List.mem_map.mp hm
  change q = p at hqp
  subst q
  have hp : Prime p := (ht _ hqb).1
  obtain ⟨l, r, hsplit⟩ := List.append_of_mem hqb
  refine ⟨p, b, l ++ r, hm, hp, no_bot hp ht hmax, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply ht
    rw [hsplit]
    simp only [List.mem_append, List.mem_cons]
    exact (List.mem_append.mp hz).imp_right Or.inr
  · rw [hsplit]
    simp only [top, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    ac_rfl
  · rw [hsplit]
    simp only [bot, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    ac_rfl
  · intro h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h
    exact hsplit

private theorem tight {A B C E : Nat} (hA : 0 < A) (hAB : A ≤ B)
    (hC : 0 < C) (hCE : C ≤ E) (h : A * C = B * E) : A = B ∧ C = E := by
  constructor
  · exact Nat.le_antisymm hAB (Nat.le_of_mul_le_mul_right
      (by rw [h]; exact Nat.mul_le_mul_left _ hCE) hC)
  · exact Nat.le_antisymm hCE (Nat.le_of_mul_le_mul_left
      (by rw [h]; exact Nat.mul_le_mul_right _ hAB) hA)

private theorem peak_forces {p D A B : Nat} (hp : Prime p) (hD : 2 ≤ D)
    (hd : p ∣ 2 * D + 1) (hA : 0 < A) (hle : A ≤ B)
    (he : B * (2 * D * p) = A * ((p - 1) * (2 * D + 1))) :
    p = 2 * D + 1 ∧ A = B := by
  have hp2 := hp.1
  have hupper := Nat.le_of_dvd (by omega) hd
  have haux : (p - 1) * (2 * D + 1) + (2 * D + 1) = 2 * D * p + p := by
    rw [← Nat.succ_mul, show (p - 1).succ = p by omega, Nat.mul_comm p, Nat.add_mul,
      Nat.one_mul]
  have hmul := Nat.mul_le_mul_right (2 * D * p) hle
  rw [he] at hmul
  have hbound := Nat.le_of_mul_le_mul_left hmul hA
  have heq : (p - 1) * (2 * D + 1) = 2 * D * p := by omega
  rw [heq] at he
  have hpos : 0 < 2 * D * p := Nat.mul_pos (by omega) (by omega)
  exact ⟨by omega, Nat.mul_right_cancel hpos he.symm⟩

private theorem residual_power {D a p b : Nat} {r : Factors} (hD : 2 ≤ D)
    (hp : Prime p) (hbig : D < p) (hg : Good r) (hr : ∀ z ∈ r, D < z.1)
    (hd : D ∣ 2 ^ a * (p ^ b * val r)) :
    ∃ k : Nat, D = 2 ^ k ∧ 0 < k := by
  obtain ⟨k, m, he, hm, hodd⟩ := extract_power prime_two_aux (show 0 < D by omega)
  have h1 : m = 1 := by
    by_cases h : m = 1
    · exact h
    obtain ⟨q, hq, hqm⟩ := prime_factor (show 2 ≤ m by omega)
    have hqd : q ∣ D := by
      rw [he]
      exact Nat.dvd_trans hqm (Nat.dvd_mul_left m _)
    have hle := Nat.le_of_dvd (by omega) hqd
    rcases hq.2 _ _ (Nat.dvd_trans hqd hd) with h2 | hrest
    · have heq := hq.eq_of_dvd prime_two_aux (prime_of_power hq h2)
      exact False.elim (hodd (heq ▸ hqm))
    rcases hq.2 _ _ hrest with hqp | hqr
    · have := hq.eq_of_dvd hp (prime_of_power hq hqp)
      omega
    · obtain ⟨z, hz, hzq⟩ := List.mem_map.mp (divides_mem hg hq hqr)
      have := hr z hz
      omega
  rw [h1, Nat.mul_one] at he
  refine ⟨k, he, ?_⟩
  cases k with
  | zero => rw [Nat.pow_zero] at he; omega
  | succ => omega

private theorem peak_rigidity {f t : Factors} {D : Nat} (hD : 2 ≤ D)
    (hf : Good f) (ht : Valid t) (hne : t ≠ [])
    (hdis : ∀ p ∈ t.map Prod.fst, p ∉ f.map Prod.fst)
    (he : 2 * sig f * top t * D = val f * bot t * (2 * D + 1)) :
    f = [] ∧ ∃ p b : Nat, t = [(p,b)] ∧ Prime p ∧ p = 2 * D + 1 := by
  obtain ⟨p, b, u, hmem, hp, hno, hu, htop, hbot, hsingle⟩ := peak_split hne ht
  have hcover : p ∣ 2 * D + 1 := by
    have hdiv : p ∣ val f * bot t * (2 * D + 1) := by
      rw [← he, htop]
      exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right p _)
        (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
    apply (hp.2 _ _ hdiv).resolve_left
    intro h
    have hpd := (hp.2 _ _ h).resolve_right hno
    exact hdis _ hmem (divides_mem hf hp hpd)
  obtain ⟨hv0, hvs, hvnil⟩ := product_bounds hf.2 (fun z => z.1 ^ z.2)
    (fun z => geom z.1 z.2) (fun z h e =>
      ⟨Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) h.1), geom_gt _ _ e⟩)
  obtain ⟨hb0, hbt, hbnil⟩ := product_bounds hu (fun z => z.1 - 1)
    Prod.fst (fun z h _ => by have := h.1; omega)
  change 0 < val f at hv0
  change val f ≤ sig f at hvs
  change 0 < bot u at hb0
  change bot u ≤ top u at hbt
  have hmul : sig f * top u * (2 * D * p) = val f * bot u * ((p - 1) * (2 * D + 1)) := by
    rw [htop, hbot] at he
    calc
      _ = 2 * sig f * (p * top u) * D := by ac_rfl
      _ = _ := he
      _ = _ := by ac_rfl
  obtain ⟨heq, htight⟩ := peak_forces hp hD hcover (Nat.mul_pos hv0 hb0)
    (Nat.mul_le_mul hvs hbt) hmul
  obtain ⟨hfv, huv⟩ := tight hv0 hvs hb0 hbt htight
  exact ⟨hvnil hfv, p, b, hsingle (hbnil huv), hp, heq⟩

/-- Rigidity at the even limiting equality with a fixed divisor quotient.
Only one odd prime can contribute a nontrivial limiting factor. -/
theorem extreme {f t r : Factors} {D a : Nat}
    (hD : 2 ≤ D) (_ha : 0 < a) (hg : Good ((2,a) :: (f ++ (t ++ r))))
    (hd : D ∣ 2 ^ a * (val f * (val t * val r)))
    (hr : ∀ z ∈ r, D < z.1)
    (he : 2 * sig f * top t * D = val f * bot t * (2 * D + 1)) :
    f = [] ∧ ∃ p b h : Nat, t = [(p,b)] ∧ p = 2 * D + 1 ∧ p = 2 ^ h + 1 ∧ 2 ≤ h := by
  have hnd := hg.1
  simp only [List.map_cons, List.map_append, List.nodup_cons, List.nodup_append] at hnd
  have hf : Good f := ⟨hnd.2.1, by
    intro z hz
    exact hg.2 _ (List.mem_cons_of_mem _ (List.mem_append_left _ hz))⟩
  have ht : Valid t := by
    intro z hz
    exact hg.2 _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ hz)))
  have hgr : Good r := ⟨hnd.2.2.1.2.1, by
    intro z hz
    exact hg.2 _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_right _ hz)))⟩
  have hne : t ≠ [] := by
    intro h
    have hdv : 2 ∣ val f * (2 * D + 1) := by
      simp only [h, top, bot, List.map_nil, List.prod_nil, Nat.mul_one] at he
      rw [← he]
      exact Nat.dvd_trans (Nat.dvd_mul_right 2 _) (Nat.dvd_mul_right _ _)
    have hval : 2 ∣ val f := (prime_two_aux.2 _ _ hdv).resolve_right (by omega)
    exact hnd.1 (List.mem_append_left _ (divides_mem hf prime_two_aux hval))
  have hdis : ∀ p ∈ t.map Prod.fst, p ∉ f.map Prod.fst := by
    intro p hp hpf
    exact hnd.2.2.2 p hpf p (List.mem_append_left _ hp) rfl
  obtain ⟨hfnil, p, b, htone, hp, hpD⟩ := peak_rigidity hD hf ht hne hdis he
  have hd' : D ∣ 2 ^ a * (p ^ b * val r) := by
    simpa only [hfnil, htone, val, List.map_nil, List.prod_nil, List.map_cons,
      List.prod_cons, Nat.mul_one, Nat.one_mul] using hd
  obtain ⟨k, hk, hk0⟩ := residual_power hD hp (by omega) hgr hr hd'
  refine ⟨hfnil, p, b, k+1, htone, hpD, ?_, by omega⟩
  rw [Nat.pow_succ', ← hk, ← hpD]

end Near
