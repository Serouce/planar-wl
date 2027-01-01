module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-! The extremal argument uses neither a graph library nor a derivative. -/
@[expose] public section
noncomputable section
namespace WL

abbrev Pt := ℝ × ℝ

def sq (u v : Pt) : ℝ := (u.1 - v.1)^2 + (u.2 - v.2)^2
def ip (u v : Pt) : ℝ := u.1 * v.1 + u.2 * v.2
def turn (v : Pt) : Pt := (v.2, -v.1)

theorem sq_comm (p q : Pt) : sq p q = sq q p := by unfold sq; ring

theorem secant (p v : Pt) (hp : 0 < p.2) (hv : 0 < v.2)
    (hx : v.1 < p.1) (he : ip p p = ip v v) :
    ip (p-v) v < 0 ∧ 0 < ip (p-v) (turn v) := by
  simp only [ip, turn, Prod.fst_sub, Prod.snd_sub] at *
  have hsum : 0 < (v.1 * v.1 + v.2 * v.2) + (p.1*v.1 + p.2*v.2) := by
    nlinarith [sq_nonneg (p.1 + v.1), sq_pos_of_pos (add_pos hp hv)]
  constructor
  · nlinarith [sq_pos_of_pos (sub_pos.mpr hx), sq_nonneg (p.2-v.2)]
  · have h := mul_pos (sub_pos.mpr hx) hsum
    have hh : 0 < (p.2 + v.2) *
        ((p.1 - v.1)*v.2 + (p.2 - v.2)*(-v.1)) := by
      nlinarith only [h, congrArg (fun z : ℝ => z * v.1) he]
    exact pos_of_mul_pos_right hh (by linarith)

/-- Three equal-radius vectors in the open upper half-plane. -/
theorem arc (u v w : Pt) (hu : 0 < u.2) (hv : 0 < v.2) (hw : 0 < w.2)
    (huv : v.1 < u.1) (hwv : v.1 < w.1)
    (eu : ip u u = ip v v) (ew : ip w w = ip v v) :
    0 < ip (u-v) (w-v) := by
  obtain ⟨nu, pu⟩ := secant u v hu hv huv eu
  obtain ⟨nw, pw⟩ := secant w v hw hv hwv ew
  have h : 0 < ip v v * ip (u-v) (w-v) := by
    have identity : ip v v * ip (u-v) (w-v) =
        ip (u-v) v * ip (w-v) v + ip (u-v) (turn v) * ip (w-v) (turn v) := by
      simp only [ip, turn]; ring
    rw [identity]
    exact add_pos (mul_pos_of_neg_of_neg nu nw) (mul_pos pu pw)
  exact pos_of_mul_pos_right h (by unfold ip; nlinarith [sq_nonneg v.1, sq_nonneg v.2])

/-- Three longest edges arranged in increasing horizontal order force a longer fourth. -/
theorem fourth (a c b d : Pt) (ha : 0 < a.2) (hc : 0 < c.2)
    (hb : b.2 < 0) (hd : d.2 < 0) (hac : a.1 < c.1) (hbd : b.1 < d.1)
    (hab : sq a b = sq a d) (hcd : sq c d = sq a d) : sq a d < sq c b := by
  have norm (p q : Pt) : ip (p-q) (p-q) = sq p q := by
    simp only [ip, sq, Prod.fst_sub, Prod.snd_sub]; ring
  have h := arc (a-b) (a-d) (c-d)
    (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (by simp; linarith)
    (by rw [norm, norm, hab]) (by rw [norm, norm, hcd])
  simp only [ip, Prod.fst_sub, Prod.snd_sub, sq] at *
  linarith

/-- In any two finite sets on opposite sides of a line some longest cross
edge has an endpoint on no other longest edge. -/
theorem leaf (A B : Finset Pt) (neA : A.Nonempty) (neB : B.Nonempty)
    (up : ∀ u ∈ A, 0 < u.2) (lo : ∀ v ∈ B, v.2 < 0) :
    ∃ a ∈ A, ∃ b ∈ B,
      (∀ x ∈ A, ∀ y ∈ B, sq x y ≤ sq a b) ∧
      ((∀ y ∈ B, sq a y = sq a b → y = b) ∨
       (∀ x ∈ A, sq x b = sq a b → x = a)) := by
  classical
  let E := A ×ˢ B
  obtain ⟨r, hr, hmax⟩ := E.exists_max_image (fun p => sq p.1 p.2)
    (Finset.nonempty_product.mpr ⟨neA, neB⟩)
  let M := sq r.1 r.2
  have bound (x) (hx : x ∈ A) (y) (hy : y ∈ B) : sq x y ≤ M :=
    hmax (x,y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  let L := E.filter (fun p => sq p.1 p.2 = M)
  obtain ⟨⟨a, b⟩, hab, left⟩ := L.exists_min_image (fun p => p.1.1)
    ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
  obtain ⟨hab', eab⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab'
  change sq a b = M at eab
  have finish (p q : Pt) (hp : p ∈ B) (hq : q ∈ B)
      (ep : sq a p = M) (eq : sq a q = M) (lt : p.1 < q.1) :
      ∀ x ∈ A, sq x q = sq a q → x = a := by
    intro x hx ex
    have le : a.1 ≤ x.1 :=
      left (x,q) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, hq⟩, ex.trans eq⟩)
    rcases le.eq_or_lt with he|hlt
    · have hy : x.2 = a.2 := by
        unfold sq at ex
        rw [he] at ex
        nlinarith [up a ha, up x hx, lo q hq]
      exact Prod.ext he.symm hy
    · exact False.elim ((not_lt_of_ge (bound x hx p hp))
        (eq ▸ fourth a x p q (up a ha) (up x hx) (lo p hp) (lo q hq)
          hlt lt (ep.trans eq.symm) ex))
  by_cases h : ∀ y ∈ B, sq a y = sq a b → y = b
  · exact ⟨a, ha, b, hb, by rw [eab]; exact bound, .inl h⟩
  push Not at h
  obtain ⟨d, hd, ed, hne⟩ := h
  have ed' := ed.trans eab
  rcases lt_trichotomy b.1 d.1 with lt|eq|gt
  · exact ⟨a, ha, d, hd, by rw [ed']; exact bound, .inr (finish b d hb hd eab ed' lt)⟩
  · exfalso
    apply hne
    apply Prod.ext eq.symm
    unfold sq at ed
    rw [eq] at ed
    nlinarith [lo b hb, lo d hd, up a ha]
  · exact ⟨a, ha, b, hb, by rw [eab]; exact bound, .inr (finish d b hd hb ed' eab gt)⟩

end WL
