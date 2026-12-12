import Near.Basic

namespace Near

private theorem period {x t m : Nat} (e : Nat) (ht : x ^ t % m = 1) :
    x ^ e % m = x ^ (e % t) % m := by
  calc
    _ = x ^ (e % t + t * (e / t)) % m := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ t), ht,
        Nat.one_pow, ← Nat.mul_mod, Nat.mul_one]

private theorem factor_eq {p d : Nat} (hp : Prime p) (hd : 2 ≤ d) (dvd : d ∣ p) :
    p = d := by
  obtain ⟨q, hq⟩ := dvd
  have h := hp.1
  rcases hp.2 d q (hq ▸ Nat.dvd_refl p) with h₁ | h₂
  · exact Nat.dvd_antisymm h₁ ⟨q, hq⟩
  · have hqpos : q > 0 := by
      apply Classical.byContradiction
      intro hno
      rw [Nat.eq_zero_of_not_pos hno, Nat.mul_zero] at hq
      omega
    have := Nat.le_of_dvd hqpos h₂
    have := Nat.mul_le_mul_right q hd
    omega

theorem fermat_even {p h : Nat} (hp : Prime p) (ph : p = 2^h + 1)
    (hh : 2 ≤ h) : 2 ∣ h := by
  by_cases he : 2 ∣ h
  · exact he
  have hm := period (x := 2) (m := 3) (t := 2) h (by decide)
  rw [show h % 2 = 1 by omega] at hm
  have hv : (2 : Nat)^1 % 3 = 2 := by decide
  have hd : 3 ∣ p := by omega
  have := factor_eq hp (by decide) hd
  have := Nat.pow_le_pow_right (n := 2) (by decide) hh
  omega

/-- For the indicated primes, any exponent yielding 1 modulo p is divisible by four. -/
theorem exp_four {p h a : Nat} (hp : Prime p) (ph : p = 2^h + 1) (hh : 2 ≤ h)
    (ha : p ∣ 2^a - 1) : 4 ∣ a := by
  have hpos := hp.1
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have ham : 2^a % p = 1 := by
    have hsub := Nat.sub_add_cancel (Nat.two_pow_pos a)
    calc
      _ = (2^a - 1 + 1) % p := by rw [hsub]
      _ = _ := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ha, Nat.zero_add, h1, h1]
  have h2 : (2^h)^2 % p = 1 := by
    apply Eq.trans _ h1
    apply Nat.mod_eq_mod_iff.mpr
    refine ⟨1, 2^h, ?_⟩
    rw [Nat.pow_two, Nat.one_mul, ph, Nat.mul_add, Nat.mul_one]
    omega
  have even : ∀ i j : Nat, a * i = h * j → 2 ∣ j := by
    intro i j hij
    have hi : (2^h)^j % p = 1 := by
      rw [← Nat.pow_mul, ← hij, Nat.pow_mul, Nat.pow_mod (2^a), ham, Nat.one_pow, h1]
    rw [period j h2] at hi
    by_cases he : 2 ∣ j
    · exact he
    rw [show j % 2 = 1 by omega, Nat.pow_one,
      Nat.mod_eq_of_lt (show 2 ^ h < p by omega)] at hi
    have := Nat.pow_le_pow_right (n := 2) (by decide) hh
    omega
  obtain ⟨s, hs⟩ := fermat_even hp ph hh
  obtain ⟨u, hu⟩ := even h a (Nat.mul_comm a h)
  have : 2 ∣ u := even s u (by
    rw [hs, hu, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm u s])
  omega

private theorem geom_first (p b : Nat) : p ∣ geom p b - 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [geomSucc, Nat.pow_succ, Nat.add_comm, Nat.add_sub_assoc (geom_pos p b)]
    exact Nat.dvd_add (Nat.dvd_mul_left p (p^b)) ih

private theorem geom_four {p : Nat} (hm : p % 4 = 1) (b : Nat) :
    geom p b % 4 = (b + 1) % 4 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [geomSucc, Nat.add_mod, ih, Nat.pow_mod p, hm, Nat.one_pow, ← Nat.add_mod]

private theorem five_impossible {a b : Nat} (ha : 4 ∣ a) (hb : b % 4 = 2)
    (hn : ¬ 31 ∣ geom 5 b) (eq : 2^(a+1)-1 = geom 5 b) : False := by
  have hid : geom 5 b * 4 + 1 = 5 ^ (b+1) := by
    rw [Nat.pow_succ]
    exact geom_id 5 b (by decide)
  have h3 : ¬ 3 ∣ b + 1 := by
    intro h
    have hm := period (x := 5) (m := 31) (t := 3) (b + 1) (by decide)
    rw [Nat.mod_eq_zero_of_dvd h, Nat.pow_zero, ← hid] at hm
    omega
  have h7 : 5 ^ (b+1) % 7 = 5 ∨ 5 ^ (b+1) % 7 = 3 := by
    rw [period (x := 5) (m := 7) (t := 6) (b+1) (by decide)]
    rcases (show (b+1) % 6 = 1 ∨ (b+1) % 6 = 5 by omega) with h | h <;>
      rw [h] <;> decide
  have ha3 : (a+1) % 3 = 1 := by
    have hm := period (x := 2) (m := 7) (t := 3) (a+1) (by decide)
    have hpow := Nat.two_pow_pos (a+1)
    rcases (show (a+1) % 3 = 0 ∨ (a+1) % 3 = 1 ∨ (a+1) % 3 = 2 by omega)
      with h | h | h
    · rw [h, Nat.pow_zero] at hm
      omega
    · exact h
    · rw [h, show (2 : Nat)^2 % 7 = 4 by decide] at hm
      omega
  have hm := period (x := 2) (m := 13) (t := 12) (a+1) (by decide)
  rw [show (a+1) % 12 = 1 by omega, Nat.pow_one] at hm
  have hm' := period (x := 5) (m := 13) (t := 4) (b+1) (by decide)
  rw [show (b+1) % 4 = 3 by omega, show (5 : Nat)^3 % 13 = 8 by decide] at hm'
  have hpow := Nat.two_pow_pos (a+1)
  omega

/-- The two geometric sums cannot coincide if divisibility by 31 is excluded for p = 5. -/
theorem collision {p h a b : Nat} (hp : Prime p) (ph : p = 2^h + 1) (hh : 2 ≤ h)
    (ha : h ≤ a) (_hb : 0 < b) (hn : p = 5 → ¬ 31 ∣ geom p b)
    (eq : 2^(a+1)-1 = geom p b) : False := by
  have hbound : 4 ≤ 2 ^ h := Nat.pow_le_pow_right (n := 2) (by decide) hh
  have ha4 : 4 ∣ a := by
    apply exp_four hp ph hh
    have hd := geom_first p b
    rw [← eq, Nat.pow_succ] at hd
    have hpos := Nat.two_pow_pos a
    have hi : p ∣ 2 * (2 ^ a - 1) := by
      rw [show 2 * (2 ^ a - 1) = 2 ^ a * 2 - 1 - 1 by omega]
      exact hd
    rcases hp.2 2 (2^a - 1) hi with h | h
    · have := Nat.le_of_dvd (by decide) h
      omega
    · exact h
  have hb4 : b % 4 = 2 := by
    have hpd : 4 ∣ 2 ^ h := Nat.pow_dvd_pow 2 hh
    have hm := geom_four (p := p) (by omega) b
    have had : 4 ∣ 2 ^ (a+1) := Nat.pow_dvd_pow 2 (show 2 ≤ a+1 by omega)
    have hpos := Nat.two_pow_pos (a+1)
    omega
  have he := fermat_even hp ph hh
  have hm := period (x := 2) (m := 5) (t := 4) h (by decide)
  rcases (show h % 4 = 0 ∨ h % 4 = 2 by omega) with h0 | h2
  · rw [h0, Nat.pow_zero] at hm
    have hp5 : p % 5 = 2 := by omega
    have hpa : (p-1) % 5 = 1 := by omega
    have hm' := period (x := 2) (m := 5) (t := 4) (a+1) (by decide)
    rw [show (a+1) % 4 = 1 by omega, Nat.pow_one] at hm'
    have hpos := Nat.two_pow_pos (a+1)
    have hg5 : geom p b % 5 = 1 := by omega
    have hid : geom p b * (p-1) + 1 = p^(b+1) := by
      rw [Nat.pow_succ]
      exact geom_id p b hp.1
    have hi := congrArg (fun x : Nat => x % 5) hid
    rw [Nat.add_mod, Nat.mul_mod, hg5, hpa, Nat.pow_mod p, hp5,
      period (x := 2) (m := 5) (t := 4) (b+1) (by decide),
      show (b+1) % 4 = 3 by omega] at hi
    contradiction
  · rw [h2, show (2 : Nat)^2 % 5 = 4 by decide] at hm
    have hd : 5 ∣ p := by omega
    have heq := factor_eq hp (by decide) hd
    rw [heq] at hn eq
    exact five_impossible ha4 hb4 (hn rfl) eq

end Near
