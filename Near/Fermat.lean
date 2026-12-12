import Near.Collision

/-!
An elementary obstruction at a prime of the form p = 2^h + 1.

Let A = 2^(a+1) − 1 and B = 1 + p + ... + p^b. The equation in
`fermat_obstruction` requires σ(u)/u = (1 + 1/A)(1 + 1/((p−1)B)).
This first excludes 3 as a factor of u, then forces AB to divide u.
If A ≠ B, four distinct divisors already make σ(u) too large.
If A = B, the congruences in `Near.Collision` force p = 5 and 31 ∣ B.
The size bound then forces A = B = 31.
-/

namespace Near

private theorem twoPrime : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro x y h
  have := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at this
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hx)
  rw [hx, Nat.one_mul, Nat.mod_mod] at this
  exact Or.inr (Nat.dvd_of_mod_eq_zero this)

private theorem coprime_of_notdvd {x p : Nat} (hp : Prime p) (hx : ¬ p ∣ x) :
    x.Coprime p := by
  have gp := Nat.gcd_dvd_right x p
  have gx := Nat.gcd_dvd_left x p
  obtain ⟨y, hy⟩ := gp
  have hp2 := hp.1
  rcases hp.2 _ _ (show p ∣ x.gcd p * y by rw [← hy]; exact Nat.dvd_refl _) with h | h
  · exact False.elim (hx (Nat.dvd_trans h gx))
  have yp : 0 < y := by
    by_cases ey : y = 0
    · rw [ey, Nat.mul_zero] at hy
      omega
    omega
  have py := Nat.le_of_dvd yp h
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have g1 := Nat.le_of_mul_le_mul_right
    (show x.gcd p * y ≤ 1 * y by rw [← hy, Nat.one_mul]; exact py) yp
  by_cases ez : x.gcd p = 0
  · rw [ez, Nat.zero_mul] at hy
    omega
  omega

private theorem erase_split {x : Nat} {ds : List Nat} (hx : x ∈ ds) :
    ds.sum = x + (ds.erase x).sum := by
  induction ds with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases eq : x = y
    · subst y
      rw [List.erase_cons_head, List.sum_cons]
    · have hxy : ¬(y == x) = true := by simp [Ne.symm eq]
      have h : x ∈ ys := (List.mem_cons.mp hx).resolve_left eq
      rw [List.erase_cons_tail hxy, List.sum_cons, List.sum_cons, ih h]
      omega

/-- The four divisors w, Aw, Bw, ABw suffice even when A and B share factors. -/
private theorem four_sum_bound {A B w s : Nat} (ha : 1 < A) (hb : 1 < B)
    (ne : A ≠ B) (hw : 0 < w) (hs : IsSigma (A*B*w) s) :
    (A+1)*(B+1)*w ≤ s := by
  obtain ⟨ds, _, hmem, hsum⟩ := hs
  have h₁ : w ∈ ds := (hmem _).mpr (Nat.dvd_mul_left _ _)
  have h₂ : A*w ∈ ds := (hmem _).mpr ⟨B, by ac_rfl⟩
  have h₃ : B*w ∈ ds := (hmem _).mpr ⟨A, by ac_rfl⟩
  have h₄ : A*B*w ∈ ds := (hmem _).mpr (Nat.dvd_refl _)
  have lt₁ : w < A*w := by simpa using Nat.mul_lt_mul_of_pos_right ha hw
  have lt₂ : w < B*w := by simpa using Nat.mul_lt_mul_of_pos_right hb hw
  have lt₃ : A*w < A*B*w := by
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left lt₂ (by omega)
  have lt₄ : B*w < A*B*w := by
    rw [Nat.mul_comm A B, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left lt₁ (by omega)
  have ab : B*w ≠ A*w := fun e => ne (Nat.mul_right_cancel hw e.symm)
  have h₂' := (List.mem_erase_of_ne (show A*w ≠ w by omega)).mpr h₂
  have h₃' := (List.mem_erase_of_ne ab).mpr
    ((List.mem_erase_of_ne (show B*w ≠ w by omega)).mpr h₃)
  have h₄' := (List.mem_erase_of_ne (show A*B*w ≠ B*w by omega)).mpr
    ((List.mem_erase_of_ne (show A*B*w ≠ A*w by omega)).mpr
    ((List.mem_erase_of_ne (show A*B*w ≠ w by omega)).mpr h₄))
  rw [← hsum, erase_split h₁, erase_split h₂', erase_split h₃', erase_split h₄']
  have e : (A+1)*(B+1)*w = A*B*w + B*w + A*w + w := by grind
  rw [e]
  omega

private theorem final_contradiction {A B c u s : Nat} (ha : 1 < A) (hb : 1 < B)
    (ne : A ≠ B) (hc : 1 < c) (hu : 0 < u) (hs : IsSigma u s) (hd : A*B ∣ u)
    (eq : A*B*s*c = (A+1)*(B*c+1)*u) : False := by
  obtain ⟨w, rfl⟩ := hd
  have hw : 0 < w := by
    apply Classical.byContradiction
    intro hn
    rw [Nat.eq_zero_of_not_pos hn, Nat.mul_zero] at hu
    omega
  have he : s*c = (A+1)*(B*c+1)*w := by
    apply Nat.mul_left_cancel (show 0 < A*B from Nat.mul_pos (by omega) (by omega))
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, eq]
    ac_rfl
  have le := Nat.mul_le_mul_right c (four_sum_bound ha hb ne hw hs)
  rw [he] at le
  have lt : B*c+1 < (B+1)*c := by rw [Nat.add_mul, Nat.one_mul]; omega
  have lt' := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left lt
    (show 0 < A+1 by omega)) hw
  rw [show (A+1)*((B+1)*c)*w = (A+1)*(B+1)*w*c by ac_rfl] at lt'
  omega

private theorem paired_geom {p t : Nat} (ht : p+1 = 2*t) (b : Nat) :
    2 ∣ geom p b → t ∣ geom p b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    match b with
    | 0 => simp
    | 1 =>
      have he : geom p 1 = 2*t := by simp [geomSucc]; omega
      intro _
      rw [he]
      exact Nat.dvd_mul_left _ _
    | b+2 =>
      have he : geom p (b+2) = geom p b + 2*t*p^(b+1) := by
        rw [geomSucc, geomSucc, Nat.pow_succ _ (b+1), ← ht]
        grind
      rw [he]
      intro hd
      have h₂ : 2 ∣ 2*t*p^(b+1) := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _
      have ht' : t ∣ 2*t*p^(b+1) := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
      exact Nat.dvd_add (ih b (by omega) ((Nat.dvd_add_iff_left h₂).mpr hd)) ht'

private theorem exp_three {a : Nat} (ha : 4 ∣ a) : 3 ∣ 2^a - 1 := by
  obtain ⟨x, rfl⟩ := ha
  have he : (2^(4*x))%3 = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, show 2^4%3 = 1 by decide, Nat.one_pow]
  omega

private theorem strict_ratio {A X t : Nat}
    (ht : 0 < t) (hA : 2*t ≤ A) (hX : 2*t+2 ≤ X) :
    (A+1)*(X+1)*t < A*X*(t+1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hX
  have e : (2*t+r)*(2*t+2+s)*(t+1) =
      (2*t+r+1)*(2*t+2+s+1)*t + t + t*(s+r) + r*(s+2) := by grind
  rw [e]
  omega

private theorem small_factor_excluded {A X t u s : Nat}
    (ht : 1 < t) (hA : 2*t ≤ A) (hX : 2*t+2 ≤ X)
    (hu : 0 < u) (hs : IsSigma u s)
    (eq : A*X*s = (A+1)*(X+1)*u) : ¬ t ∣ u := by
  rintro ⟨w, rfl⟩
  have hw : 0 < w := by
    apply Classical.byContradiction
    intro hn
    rw [Nat.eq_zero_of_not_pos hn, Nat.mul_zero] at hu
    omega
  have le : (t+1)*w ≤ s := by
    obtain ⟨ds, _, hmem, hsum⟩ := hs
    have lt : w < t*w := by simpa using Nat.mul_lt_mul_of_pos_right ht hw
    have h₁ : w ∈ ds := (hmem _).mpr (Nat.dvd_mul_left _ _)
    have h₂ : t*w ∈ ds := (hmem _).mpr (Nat.dvd_refl _)
    have h₂' := (List.mem_erase_of_ne (show t*w ≠ w by omega)).mpr h₂
    rw [← hsum, erase_split h₁, erase_split h₂', Nat.add_mul, Nat.one_mul]
    omega
  have lt := Nat.mul_lt_mul_of_pos_right (strict_ratio (show 0 < t by omega) hA hX) hw
  have le' := Nat.mul_le_mul_left (A*X) le
  rw [eq, ← Nat.mul_assoc, ← Nat.mul_assoc] at le'
  omega

/-- A necessary condition, with no bound on the number of prime divisors of u.
The conclusion does not assert that the remaining case is attained. -/
theorem fermat_obstruction {p h a b u s : Nat} (hp : Prime p) (ph : p = 2^h + 1) (hh : 2 ≤ h)
    (ha : h ≤ a) (hb : 0 < b) (hu : 0 < u) (hs : IsSigma u s)
    (eq : (2^(a+1)-1) * geom p b * s * (p-1) = 2^(a+1)*p^(b+1)*u) :
    p = 5 ∧ a = 4 ∧ b = 2 ∧ 31^2 ∣ u := by
  let A := 2^(a+1)-1
  let B := geom p b
  have hdiv : A * B ∣ 2^(a+1)*p^(b+1)*u := by
    rw [← eq]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _
  have h4 : 4 ∣ 2^h := Nat.pow_dvd_pow 2 hh
  have hp5 : 5 ≤ p := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hh
    omega
  have hA : 7 ≤ A := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ a+1 by omega)
    unfold A
    omega
  have hB : 6 ≤ B := by
    have := geom_gt p b hb
    have := Nat.le_pow (a:=p) hb
    unfold B
    omega
  have hX : 24 ≤ B*(p-1) :=
    Nat.mul_le_mul hB (show 4 ≤ p-1 by omega)
  have heq : A*B*s*(p-1) = (A+1)*(B*(p-1)+1)*u := by
    rw [show A+1 = 2^(a+1) from Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)),
      show B*(p-1)+1 = p^b*p from geom_id _ _ hp.1, ← Nat.pow_succ]
    exact eq
  have heq' : A*(B*(p-1))*s = (A+1)*(B*(p-1)+1)*u := by rw [← heq]; ac_rfl
  have nd₃ : ¬ 3 ∣ u := small_factor_excluded (by decide) (by omega) (by omega) hu hs heq'
  have nd₃' : ¬ 3 ∣ A*B := by
    intro h
    have c₃ := coprime_of_notdvd hp (show ¬ p ∣ 3 from
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have c₂ := coprime_of_notdvd twoPrime (show ¬ 2 ∣ 3 by decide)
    exact nd₃ (((c₂.pow_right (a+1)).mul_right (c₃.pow_right (b+1))).dvd_of_dvd_mul_left
      (Nat.dvd_trans h hdiv))
  have hpA : ¬ p ∣ A := by
    intro hd
    have d₃ : 3 ∣ A := exp_three (exp_four hp ph hh hd)
    exact nd₃' (Nat.dvd_mul_right_of_dvd d₃ B)
  have hpB : ¬ p ∣ B := by
    intro hd
    have h₁ := Nat.dvd_mul_right_of_dvd hd (p-1)
    have h₂ : p ∣ B*(p-1) + 1 := by
      rw [show B*(p-1) + 1 = p^b*p from geom_id p b hp.1]
      exact Nat.dvd_mul_left _ _
    have h₃ := Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₁).mpr h₂)
    omega
  have h₂A : ¬ 2 ∣ A := by
    unfold A
    rw [Nat.pow_succ]
    have : 0 < 2^a := Nat.pow_pos (by decide)
    omega
  have h₂B : ¬ 2 ∣ B := by
    intro hd
    let t := (p+1)/2
    have ht : p+1 = 2*t := by unfold t; omega
    have htB : t ∣ B := paired_geom ht b hd
    obtain ⟨r, hr⟩ := fermat_even hp ph hh
    have hm : (2^h)%3 = 1 := by
      rw [hr, Nat.pow_mul, Nat.pow_mod, show 2^2%3 = 1 by decide, Nat.one_pow]
    have d₃ : 3 ∣ t := by omega
    exact nd₃' (Nat.dvd_trans d₃ (Nat.dvd_trans htB (Nat.dvd_mul_left B A)))
  have cp := (coprime_of_notdvd hp hpA).mul_left (coprime_of_notdvd hp hpB)
  have c₂ := (coprime_of_notdvd twoPrime h₂A).mul_left (coprime_of_notdvd twoPrime h₂B)
  have hd := ((c₂.pow_right (a+1)).mul_right (cp.pow_right (b+1))).dvd_of_dvd_mul_left hdiv
  have hcol : A = B := by
    apply Classical.byContradiction
    intro hne
    exact final_contradiction (by omega) (by omega) hne (by omega) hu hs hd heq
  have h₅ : p = 5 := by
    apply Classical.byContradiction
    intro hn
    exact collision hp ph hh ha hb (fun e => False.elim (hn e)) hcol
  have h₃₁ : 31 ∣ B := by
    apply Classical.byContradiction
    intro hn
    exact collision hp ph hh ha hb (fun _ => hn) hcol
  have hB' : B = 31 := by
    have d := Nat.dvd_trans h₃₁ (Nat.dvd_trans (Nat.dvd_mul_left B A) hd)
    by_cases large : 62 ≤ B
    · have hX' := Nat.mul_le_mul large (show 4 ≤ p-1 by omega)
      exact False.elim (small_factor_excluded (by decide) (by omega) (by omega) hu hs heq' d)
    omega
  have ha' : a = 4 := by
    unfold A at hcol
    by_cases l : a < 4
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a+1 ≤ 4 by omega)
      omega
    by_cases g : 4 < a
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 6 ≤ a+1 by omega)
      omega
    omega
  have hb' : b = 2 := by
    unfold B at hB'
    rw [h₅] at hB'
    have e := geom_id 5 b (by decide)
    rw [hB'] at e
    by_cases l : b < 2
    · have := Nat.pow_le_pow_right (show 0 < 5 by decide) (show b ≤ 1 by omega)
      omega
    by_cases g : 2 < b
    · have := Nat.pow_le_pow_right (show 0 < 5 by decide) (show 3 ≤ b by omega)
      omega
    omega
  rw [hcol, hB'] at hd
  exact ⟨h₅, ha', hb', hd⟩

/-- An immediate contradiction if u has no small nontrivial divisor. -/
theorem fermat_impossible {p h a b u s : Nat} (hp : Prime p) (ph : p = 2^h + 1) (hh : 2 ≤ h)
    (ha : h ≤ a) (hb : 0 < b) (hu : 0 < u) (hs : IsSigma u s)
    (rough : ∀ t : Nat, 2 ≤ t → t ≤ 31 + p → ¬ t ∣ u)
    (eq : (2^(a+1)-1) * geom p b * s * (p-1) = 2^(a+1)*p^(b+1)*u) : False := by
  have hd := (fermat_obstruction hp ph hh ha hb hu hs eq).2.2.2
  exact rough 31 (by decide) (by omega) (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)

end Near
