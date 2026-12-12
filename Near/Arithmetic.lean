import Near.Basic

/-!
Derive the prime-power product formula directly from the divisor definition.
The decomposition uses a proper divisor descent and Euclid's lemma. For a prime
not dividing the remaining factor, the list step splits divisors according to
whether the new prime divides them.
-/

namespace Near

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem IsSigma.unique {n s t : Nat} (hs : IsSigma n s) (ht : IsSigma n t) : s = t := by
  obtain ⟨xs, hx, ex, rfl⟩ := hs
  obtain ⟨ys, hy, ey, rfl⟩ := ht
  exact perm_sum ((List.perm_ext_iff_of_nodup hx hy).mpr
    (fun d => (ex d).trans (ey d).symm))

theorem prime_factor {n : Nat} (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, 2 ≤ m ∧ m < n ∧ m ∣ n
    · obtain ⟨m, hm, hmn, hd⟩ := h
      obtain ⟨p, hp, hpm⟩ := ih m hmn hm
      exact ⟨p, hp, Nat.dvd_trans hpm hd⟩
    refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl n⟩
    intro x y hxy
    by_cases hx : n ∣ x
    · exact Or.inl hx
    have hg : n.gcd x = 1 := by
      have hd := Nat.gcd_dvd_left n x
      have hl := Nat.le_of_dvd (show 0 < n by omega) hd
      have hne : n.gcd x ≠ n := by
        intro he
        exact hx (he ▸ Nat.gcd_dvd_right n x)
      have hpos := Nat.gcd_pos_of_pos_left x (show 0 < n by omega)
      have hsmall : ¬2 ≤ n.gcd x := fun h2 => h ⟨_, h2, by omega, hd⟩
      omega
    have hh := Nat.dvd_gcd (Nat.dvd_mul_right n y) hxy
    rw [Nat.gcd_mul_right, hg, Nat.one_mul] at hh
    exact Or.inr hh

theorem extract_power {p n : Nat} (hp : Prime p) (hn : 0 < n) :
    ∃ e m : Nat, n = p ^ e * m ∧ 0 < m ∧ ¬p ∣ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · have hp2 := hp.1
      obtain ⟨e, m, he, hm, hnd⟩ := ih (n / p) (Nat.div_lt_self hn hp2)
        (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega))
      refine ⟨e + 1, m, ?_, hm, hnd⟩
      rw [Nat.pow_succ', Nat.mul_assoc, ← he, Nat.mul_div_cancel' hd]
    · exact ⟨0, n, by simp, hn, hd⟩

theorem head_dvd {p e : Nat} (he : 0 < e) : p ∣ p ^ e := by
  simpa using Nat.pow_dvd_pow p (show 1 ≤ e from he)

theorem mem_divides {l : List (Nat × Nat)} {p : Nat} (hl : Good l)
    (hm : p ∈ l.map Prod.fst) : Prime p ∧ p ∣ val l := by
  induction l with
  | nil => simp at hm
  | cons z l ih =>
    have hz := hl.2 z (by simp)
    have ht : Good l := ⟨(List.nodup_cons.mp hl.1).2,
      fun w hw => hl.2 w (List.mem_cons_of_mem z hw)⟩
    rcases List.mem_cons.mp hm with rfl | h
    · exact ⟨hz.1, Nat.dvd_trans (head_dvd hz.2) (Nat.dvd_mul_right (z.1 ^ z.2) (val l))⟩
    · obtain ⟨hp, hd⟩ := ih ht h
      exact ⟨hp, Nat.dvd_trans hd (Nat.dvd_mul_left (val l) (z.1 ^ z.2))⟩

theorem prime_of_power {p q e : Nat} (hp : Prime p) (hd : p ∣ q ^ e) : p ∣ q := by
  induction e with
  | zero =>
    have h := Nat.dvd_one.mp hd
    have := hp.1
    omega
  | succ e ih =>
    rw [Nat.pow_succ] at hd
    exact (hp.2 _ _ hd).elim ih id

theorem divides_mem {l : List (Nat × Nat)} {p : Nat} (hl : Good l)
    (hp : Prime p) (hd : p ∣ val l) : p ∈ l.map Prod.fst := by
  induction l with
  | nil =>
    have h := Nat.dvd_one.mp hd
    have := hp.1
    omega
  | cons z l ih =>
    have hz := hl.2 z (by simp)
    have ht : Good l := ⟨(List.nodup_cons.mp hl.1).2,
      fun w hw => hl.2 w (List.mem_cons_of_mem z hw)⟩
    rcases hp.2 (z.1 ^ z.2) (val l) hd with hd' | hd'
    · exact List.mem_cons.mpr (Or.inl (hp.eq_of_dvd hz.1 (prime_of_power hp hd')))
    · exact List.mem_cons_of_mem _ (ih ht hd')

theorem omega_good {l : List (Nat × Nat)} (h : Good l) : OmegaLE (val l) l.length :=
  ⟨l.map Prod.fst, by simp, fun _ hp hd => divides_mem h hp hd⟩

private theorem decompose {n : Nat} (hn : 0 < n) : ∃ l, Good l ∧ val l = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 1
    · exact ⟨[], by simp [Good], h.symm⟩
    obtain ⟨p, hp, hd⟩ := prime_factor (show 2 ≤ n by omega)
    obtain ⟨e, m, he, hm, hnd⟩ := extract_power hp hn
    have he0 : 0 < e := by
      cases e with
      | zero => simp at he; exact False.elim (hnd (he ▸ hd))
      | succ => omega
    have hlt : m < n := by
      have hpe : 1 < p ^ e := Nat.le_trans hp.1 (Nat.le_pow he0)
      simpa [← he] using Nat.mul_lt_mul_of_pos_right hpe hm
    obtain ⟨l, hl, hval⟩ := ih m hlt hm
    have hnot : p ∉ l.map Prod.fst := by
      intro hmem
      exact hnd (hval ▸ (mem_divides hl hmem).2)
    refine ⟨(p, e) :: l, ⟨List.nodup_cons.mpr ⟨hnot, hl.1⟩, ?_⟩, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hp, he0⟩
      · exact hl.2 z hz
    · change p ^ e * val l = n
      rw [hval, ← he]

private theorem geom_shift (p e : Nat) : geom p (e+1) = 1 + p * geom p e := by
  induction e with
  | zero => simp [geomSucc]
  | succ e ih =>
    rw [geomSucc, congrArg (fun x => x + p ^ (e + 1 + 1)) ih]
    have hstep : geom p (e + 1) = geom p e + p ^ (e + 1) := rfl
    rw [hstep, Nat.mul_add, Nat.pow_succ' (n := e + 1), Nat.add_assoc]

private theorem sum_scale (p : Nat) (l : List Nat) :
    (l.map (p * ·)).sum = p * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem remove_power {p d e m : Nat} (hp : Prime p)
    (hnd : ¬p ∣ d) (h : d ∣ p ^ e * m) : d ∣ m := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at h
    obtain ⟨q, hq⟩ := h
    have hdq : p ∣ d * q := hq ▸ Nat.dvd_mul_right p (p ^ e * m)
    obtain ⟨r, hr⟩ := (hp.2 _ _ hdq).resolve_left hnd
    rw [hr, Nat.mul_left_comm d] at hq
    exact ih ⟨r, Nat.mul_left_cancel hp0 hq⟩

private theorem divisors_step {p d e m : Nat} (hp : Prime p) :
    d ∣ p ^ (e + 1) * m ↔ d ∣ m ∨ ∃ y, y ∣ p ^ e * m ∧ p * y = d := by
  constructor
  · intro h
    by_cases hpd : p ∣ d
    · obtain ⟨y, rfl⟩ := hpd
      rw [Nat.pow_succ', Nat.mul_assoc] at h
      exact Or.inr ⟨y, Nat.dvd_of_mul_dvd_mul_left
        (Nat.lt_of_lt_of_le (by decide) hp.1) h, rfl⟩
    · exact Or.inl (remove_power hp hpd h)
  · rintro (hm | ⟨y, hy, rfl⟩)
    · exact Nat.dvd_trans hm (Nat.dvd_mul_left m _)
    · rw [Nat.pow_succ', Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left _ hy

theorem sigma_mul_power {p m s : Nat} (e : Nat) (hp : Prime p)
    (hnd : ¬p ∣ m) (hs : IsSigma m s) : IsSigma (p ^ e * m) (geom p e * s) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  induction e with
  | zero => simpa using hs
  | succ e ih =>
    obtain ⟨base, hb, mb, sb⟩ := hs
    obtain ⟨ds, ht, mt, st⟩ := ih
    refine ⟨base ++ ds.map (p * ·), List.nodup_append.mpr ⟨hb, ?_, ?_⟩, ?_, ?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun hne heq => hne (Nat.mul_left_cancel hp0 heq)) ht)
    · intro x hx y hy heq
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      exact hnd (Nat.dvd_trans (show p ∣ x by rw [heq]; exact Nat.dvd_mul_right _ _)
        ((mb _).mp hx))
    · intro d
      simp only [List.mem_append, mb, List.mem_map, mt, divisors_step hp]
    · rw [List.sum_append, sum_scale, sb, st, geom_shift, Nat.add_mul, Nat.one_mul,
        Nat.mul_assoc]

private theorem sigma_one : IsSigma 1 1 :=
  ⟨[1], by simp, by simp [Nat.dvd_one], by simp⟩

theorem sigma_good {l : List (Nat × Nat)} (h : Good l) : IsSigma (val l) (sig l) := by
  induction l with
  | nil => exact sigma_one
  | cons z l ih =>
    have hz := h.2 z (by simp)
    have ht : Good l := ⟨(List.nodup_cons.mp h.1).2,
      fun w hw => h.2 w (List.mem_cons_of_mem z hw)⟩
    have hnd : ¬z.1 ∣ val l := by
      intro hd
      exact (List.nodup_cons.mp h.1).1 (divides_mem ht hz.1 hd)
    exact sigma_mul_power z.2 hz.1 hnd (ih ht)

theorem sigma_exists {n : Nat} (hn : 0 < n) : ∃ s, IsSigma n s := by
  obtain ⟨l, h, rfl⟩ := decompose hn
  exact ⟨_, sigma_good h⟩

theorem factor {n s k : Nat} (hn : 0 < n) (hs : IsSigma n s) (hk : OmegaLE n k) :
    ∃ l, Good l ∧ l.length ≤ k ∧ val l = n ∧ sig l = s := by
  obtain ⟨l, h, rfl⟩ := decompose hn
  obtain ⟨ps, hlen, hcover⟩ := hk
  have hsub : l.map Prod.fst ⊆ ps := by
    intro p hm
    obtain ⟨hp, hd⟩ := mem_divides h hm
    exact hcover p hp hd
  have hbound := Nat.le_trans (h.1.length_le_of_subset hsub) hlen
  rw [List.length_map] at hbound
  exact ⟨l, h, hbound, rfl, (sigma_good h).unique hs⟩

end Near
