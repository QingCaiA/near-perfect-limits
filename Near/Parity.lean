import Near.Gap
import Near.Arithmetic

namespace Near

private theorem two_prime : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro x y h
  have hm := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at hm
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hx)
  · rw [hx, Nat.one_mul, Nat.mod_mod] at hm
    exact Or.inr (Nat.dvd_of_mod_eq_zero hm)

private theorem odd_product {x y : Nat} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y) :
    ¬ 2 ∣ x * y :=
  fun h => (two_prime.2 x y h).elim hx hy

private theorem odd_factors {l : Factors} (hv : Valid l) (h : 2 ∉ l.map Prod.fst) :
    ¬ 2 ∣ val l ∧ ¬ 2 ∣ top l ∧ (l ≠ [] → 2 ∣ bot l) := by
  induction l with
  | nil => simp [val, top, Nat.dvd_one]
  | cons z l ih =>
    have hp := (hv z (by simp)).1
    have hno : ¬ 2 ∣ z.1 := fun hd =>
      h (List.mem_cons.mpr (Or.inl (two_prime.eq_of_dvd hp hd)))
    obtain ⟨hv', ht', _⟩ := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      (fun hm => h (List.mem_cons_of_mem _ hm))
    refine ⟨odd_product (fun hd => hno (prime_of_power two_prime hd)) hv',
      odd_product hno ht', fun _ => ?_⟩
    exact Nat.dvd_mul_right_of_dvd (show 2 ∣ z.1 - 1 by omega) (bot l)

private theorem val_bound {l : Factors} (hv : Valid l) :
    0 < val l ∧ val l ≤ sig l ∧ (l ≠ [] → val l < sig l) := by
  induction l with
  | nil => simp [val, sig]
  | cons z l ih =>
    obtain ⟨hp, he⟩ := hv z (by simp)
    obtain ⟨hpos, hle, _⟩ := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))
    have hlt : val (z :: l) < sig (z :: l) :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (geom_gt z.1 z.2 he) hpos)
        (Nat.mul_le_mul_left _ hle)
    have hp2 := hp.1
    exact ⟨Nat.mul_pos (Nat.pow_pos (show 0 < z.1 by omega)) hpos, Nat.le_of_lt hlt,
      fun _ => hlt⟩

/-- If both varying parts have only odd bases, either exact limit equality
forces both parts to be empty. -/
theorem odd_case {f t r : Factors} {D : Nat} (hD : 2 ≤ D)
    (hg : Good (f++(t++r))) (ht : 2 ∉ t.map Prod.fst) (hr : 2 ∉ r.map Prod.fst)
    (eq : sig f * (sig t * sig r) * D = val f * (val t * val r) * (2*D+1))
    (limitEq : sig f*top t*D = val f*bot t*(2*D+1) ∨
      sig f*top t = val f*bot t*2) : t=[] ∧ r=[] := by
  have hf : Valid f := fun z hz => hg.2 z (List.mem_append.mpr (Or.inl hz))
  have ht' : Valid t := fun z hz =>
    hg.2 z (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hz))))
  have hr' : Valid r := fun z hz =>
    hg.2 z (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hz))))
  have hp := Nat.lt_of_lt_of_le (val_bound hf).1 (val_bound hf).2.1
  obtain ⟨hot, htop, hbot⟩ := odd_factors ht' ht
  have ho := odd_product (odd_product hot (odd_factors hr' hr).1) htop
  rcases limitEq with h | h
  · have he : sig t * sig r * bot t = val t * val r * top t := by
      apply Nat.mul_left_cancel (Nat.mul_pos hp (show 0 < D by omega))
      calc
        _ = sig f * (sig t * sig r) * D * bot t := by ac_rfl
        _ = val f * (val t * val r) * (2*D+1) * bot t := by rw [eq]
        _ = val f * bot t * (2*D+1) * (val t * val r) := by ac_rfl
        _ = sig f * top t * D * (val t * val r) := by rw [h]
        _ = _ := by ac_rfl
    have ht0 : t = [] := by
      apply Classical.byContradiction
      intro hne
      apply ho
      rw [← he]
      exact Nat.dvd_mul_left_of_dvd (hbot hne) _
    subst t
    simp only [show val [] = 1 by rfl, show sig [] = 1 by rfl,
      show bot [] = 1 by rfl, show top [] = 1 by rfl, Nat.one_mul, Nat.mul_one] at he
    exact ⟨rfl, Classical.byContradiction (fun hn =>
      Nat.ne_of_lt ((val_bound hr').2.2 hn) he.symm)⟩
  · have he : sig t * sig r * bot t * 2 * D =
        val t * val r * top t * (2*D+1) := by
      apply Nat.mul_left_cancel hp
      calc
        _ = sig f * (sig t * sig r) * D * (bot t * 2) := by ac_rfl
        _ = val f * (val t * val r) * (2*D+1) * (bot t * 2) := by rw [eq]
        _ = val f * bot t * 2 * (val t * val r) * (2*D+1) := by ac_rfl
        _ = sig f * top t * (val t * val r) * (2*D+1) := by rw [h]
        _ = _ := by ac_rfl
    apply False.elim
    apply odd_product ho (show ¬ 2 ∣ 2*D+1 by omega)
    rw [← he]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _

end Near
