import Near.Bounds

namespace Near

/-- A fraction u/v between 1 and 1+j/M. -/
def Close (M j u v : Nat) := 0 < v ∧ v ≤ u ∧ M*u ≤ (M+j)*v

theorem close_step {M j u v a b : Nat} (hm : 0 < M) (hj : j ≤ M)
    (h : Close M j u v) (hb : 0 < b) (hba : b ≤ a) (he : 2*M*a ≤ (2*M+1)*b) :
    Close M (j+1) (a*u) (b*v) := by
  refine ⟨Nat.mul_pos hb h.1, Nat.mul_le_mul hba h.2.1, ?_⟩
  have hl : (2*M+1)*(M+j) ≤ (2*M)*(M+(j+1)) := by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc M j 1, Nat.mul_add (2*M) (M+j), Nat.mul_one]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) hm)
  calc
    _ = (2*M*a)*(M*u) := by ac_rfl
    _ ≤ ((2*M+1)*b)*((M+j)*v) := Nat.mul_le_mul he h.2.2
    _ = ((2*M+1)*(M+j))*(b*v) := by ac_rfl
    _ ≤ _ := by rw [← Nat.mul_assoc (2*M)]; exact Nat.mul_le_mul_right _ hl

theorem close_tall {k x : Nat} {l : Factors} (hv : Valid l) (ht : Tall k x l)
    (hl : l.length ≤ k) : Close (prec k x) l.length (val l * top l) (sig l * bot l) := by
  induction l with
  | nil => simp [val,top,sig,bot,Close]
  | cons z l ih =>
    have hz := (hv z (by simp)).1.1
    have he := geom_id z.1 z.2 hz
    have hs := (ht z (by simp)).2
    have ge := geom_ge z.1 z.2
    have hb := Nat.le_mul_of_pos_right (geom z.1 z.2) (show 0 < z.1 - 1 by omega)
    have hbig : 2 * prec k x < geom z.1 z.2 * (z.1-1) := by unfold step at hs; omega
    simp only [List.length_cons] at hl
    have recH := ih (fun w hw => hv w (by simp [hw])) (fun w hw => ht w (by simp [hw])) (by omega)
    change Close _ (l.length+1) ((z.1^z.2*val l)*(z.1*top l))
      ((geom z.1 z.2*sig l)*((z.1-1)*bot l))
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (geom _ _) (sig l)]
    apply close_step (by unfold prec; omega) (by unfold prec; omega) recH (by omega) (by omega)
    rw [← he,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

theorem close_far {k x : Nat} {l : Factors} (hv : Valid l) (hr : Far k x l)
    (hl : l.length ≤ k) : Close (prec k x) l.length (sig l) (val l) := by
  induction l with
  | nil => simp [val,sig,Close]
  | cons z l ih =>
    have hz := (hv z (by simp)).1.1
    have he := geom_id z.1 z.2 hz
    have hs := hr z (by simp)
    unfold step at hs
    simp only [List.length_cons] at hl
    have recH := ih (fun w hw => hv w (by simp [hw])) (fun w hw => hr w (by simp [hw])) (by omega)
    change Close _ (l.length+1) (geom z.1 z.2 * sig l) (z.1^z.2 * val l)
    apply close_step (by unfold prec; omega) (by unfold prec; omega) recH (Nat.pow_pos (by omega)) (geom_ge _ _)
    have ge := geom_ge z.1 z.2
    have h1 := Nat.mul_le_mul_right (geom z.1 z.2 - z.1^z.2) (show 2 * prec k x ≤ z.1-1 by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at h1
    rw [Nat.mul_comm (geom _ _) (z.1-1), Nat.mul_comm (z.1^z.2) z.1] at he
    have h2 : z.1 * z.1^z.2 = (z.1-1)*z.1^z.2 + z.1^z.2 := by
      rw [← Nat.succ_mul]; congr 1; omega
    have h3 := Nat.mul_le_mul_left (2*prec k x) ge
    have h4 := Nat.mul_le_mul_left (z.1-1) ge
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem compare_ratio {M a b u v x y j i : Nat} (hu : Close M j u v)
    (hx : Close M i x y) (h : a*v*x = b*u*y) : M*a ≤ (M+j)*b := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hu.1 hx.1)
  calc
    _ = M*(a*v*y) := by ac_rfl
    _ ≤ M*(a*v*x) := Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ hx.2.1)
    _ = (M*u)*(b*y) := by rw [h]; ac_rfl
    _ ≤ ((M+j)*v)*(b*y) := Nat.mul_le_mul_right _ hu.2.2
    _ = _ := by ac_rfl

private theorem round_down {M a b j : Nat} (h : M*a ≤ (M+j)*b) (e : j*b < M) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have ht := Nat.mul_le_mul_left M (show b+1 ≤ a by omega)
  rw [Nat.mul_add,Nat.mul_one] at ht
  rw [Nat.add_mul] at h
  omega

theorem rounding {k z a b u v x y j i : Nat} (hu : Close (prec k z) j u v)
    (hx : Close (prec k z) i x y) (hj : j ≤ k+1) (hi : i ≤ k+1)
    (hb : b ≤ size k z) (h : a*v*x = b*u*y) : a = b := by
  have h1 := compare_ratio hu hx h
  have h2 := compare_ratio hx hu (a := b) (b := a) (by
    rw [Nat.mul_right_comm b y, Nat.mul_right_comm a x]; exact h.symm)
  have h3 := Nat.mul_le_mul hj hb
  have ab := round_down h1 (by unfold prec; omega)
  have h4 := Nat.mul_le_mul hi (Nat.le_trans ab hb)
  exact Nat.le_antisymm ab (round_down h2 (by unfold prec; omega))

/-- The exact identity on the small primes, including the cut at D. -/
theorem freeze {k x D : Nat} {f t r : Factors} (hx : 2 ≤ x) (hd : 2 ≤ D)
    (hg : Good (f++(t++r))) (hl : f.length+(t.length+r.length) ≤ k)
    (hs : Small x f) (ht : Tall k x t) (hr : Far k x r) (hD : Split k x D)
    (eq : sig f * (sig t * sig r) * D = val f * (val t * val r) * (2*D+1)) :
    (D ≤ x ∧ sig f*top t*D = val f*bot t*(2*D+1)) ∨
    (step k x < D ∧ sig f*top t = val f*bot t*2) := by
  have gt : Valid t := fun z hz => hg.2 z (by simp [hz])
  have gr : Valid r := fun z hz => hg.2 z (by simp [hz])
  have h1 := close_tall gt ht (by omega)
  have h2 := close_far gr hr (by omega)
  have hp := Nat.mul_le_mul (bound_product hs) (bound_bot ht)
  rw [← Nat.pow_add] at hp
  have hq := Nat.le_trans hp (Nat.pow_le_pow_right (by omega : 0 < x)
    (by omega : f.length + t.length ≤ k))
  rcases hD with lo | hi
  · refine Or.inl ⟨lo, ?_⟩
    apply rounding h1 h2 (by omega) (by omega) (Nat.mul_le_mul hq (by omega))
    calc
      _ = (sig f*(sig t*sig r)*D)*(top t*bot t) := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl
  · refine Or.inr ⟨hi, ?_⟩
    have h3 : Close (prec k x) (t.length+1) ((2*D+1)*(val t * top t))
        ((2*D)*(sig t * bot t)) := by
      apply close_step (by unfold prec; omega) (by unfold prec; omega) h1 (by omega) (by omega)
      unfold step at hi
      rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
      omega
    apply rounding h3 h2 (by omega) (by omega) (Nat.mul_le_mul hq (by omega))
    calc
      _ = (sig f*(sig t*sig r)*D)*(top t*bot t*2) := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl

end Near
