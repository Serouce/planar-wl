module

public import Geom

@[expose] public section
noncomputable section
namespace WL

abbrev E := EuclideanSpace ℝ (Fin 2)
variable {m : ℕ}

def xy : E →+ Pt where
  toFun x := (x 0, x 1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem xy_inj : Function.Injective xy := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg (fun p : Pt => p.1) h
  · exact congrArg (fun p : Pt => p.2) h

theorem xy_sq (x y : E) : sq (xy x) (xy y) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  rfl

def ctr (X : Fin m → E) := (m : ℝ)⁻¹ • ∑ i, X i
def centered (X : Fin m → E) (i : Fin m) := xy (X i - ctr X)

theorem center_inj {X : Fin m → E} (hx : Function.Injective X) :
    Function.Injective (centered X) :=
  fun _ _ h => hx (sub_left_inj.mp (xy_inj h))

theorem m_ne (a : Fin m) : (m : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt))

theorem center_sum (a : Fin m) (X : Fin m → E) : ∑ i, centered X i = 0 := by
  unfold centered
  rw [← map_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ctr, smul_smul, mul_inv_cancel₀ (m_ne a), one_smul,
    sub_self, map_zero]

theorem center_sq (X : Fin m → E) (i j : Fin m) :
    sq (centered X i) (centered X j) = dist (X i) (X j) ^ 2 := by
  unfold centered
  rw [xy_sq, dist_sub_right]

def rad (p : Pt) := ip p p
def dot (p : Pt) : Pt →+ ℝ where
  toFun := ip p
  map_zero' := by simp [ip]
  map_add' x y := by simp only [ip, Prod.fst_add, Prod.snd_add]; ring

theorem sq_expand (p q : Pt) : sq p q = rad p + rad q - 2 * dot p q := by
  simp [rad, dot, sq, ip]
  ring

theorem row_sum (U : Fin m → Pt) (h : ∑ i, U i = 0) (i : Fin m) :
    ∑ j, sq (U i) (U j) = (m : ℝ) * rad (U i) + ∑ j, rad (U j) := by
  simp only [sq_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← map_sum, h,
    map_zero, mul_zero, sub_zero]

/-- Squared distance rows determine squared radii, after centering. -/
theorem radii {U V : Fin m → Pt} (a : Fin m) (hu : ∑ i, U i = 0) (hv : ∑ i, V i = 0)
    (hr : ∀ i, ∑ j, sq (U i) (U j) = ∑ j, sq (V i) (V j)) :
    ∀ i, rad (U i) = rad (V i) := by
  simp only [row_sum U hu, row_sum V hv] at hr
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hr i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at ht
  have ht' : ∑ i, rad (U i) = ∑ i, rad (V i) := mul_left_cancel₀ (m_ne a) (by linarith)
  intro i
  exact mul_left_cancel₀ (m_ne a) (by linarith [hr i])

/-- A scaled orthogonal coordinate system with the anchor on the horizontal axis. -/
def frame (u p : Pt) : Pt := (ip u p, u.1 * p.2 - u.2 * p.1)

theorem frame_sq (u p q : Pt) : sq (frame u p) (frame u q) = rad u * sq p q := by
  simp only [sq, frame, rad, ip]; ring

theorem frame_rad (u p : Pt) : rad (frame u p) = rad u * rad p := by
  simp only [frame, rad, ip]; ring

theorem rad_ne {u : Pt} (h : u ≠ 0) : rad u ≠ 0 := by
  intro e
  unfold rad ip at e
  exact h (Prod.ext (show u.1 = 0 by nlinarith [sq_nonneg u.2])
    (show u.2 = 0 by nlinarith [sq_nonneg u.1]))

theorem frame_inj {u : Pt} (h : rad u ≠ 0) : Function.Injective (frame u) := by
  intro p q he
  have h0 : sq p q = 0 := (mul_eq_zero.mp (by
    rw [← frame_sq, he]; simp [sq] : rad u * sq p q = 0)).resolve_left h
  unfold sq at h0
  exact Prod.ext (by nlinarith [sq_nonneg (p.2-q.2)]) (by nlinarith [sq_nonneg (p.1-q.1)])

end WL
