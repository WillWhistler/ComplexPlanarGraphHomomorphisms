module

public import SymPlGH.Core.Checkerboard.CheckerboardPacketRetraction
public import SymPlGH.Problem.Marked.MarkedCutAction

/-!
# The two ends of a marked checkerboard packet

Place the two empty-input states beside the original middle wire,
and place the two empty-output anchors beside a middle wire in
the reverse direction. The empty outer cuts have no physical pins.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r
local notation "none" => (Fin.elim0 : Fin 0 → Bool)
local notation "packet" => Fin.append u (Fin.append v w)
local notation "currents" => Fin.append p (Fin.append q s)

private def ends {α : Type} (n : ℕ) : (Fin n → α) ≃ (Fin (0 + (n + 0)) → α) where
  toFun f := f ∘ Fin.cast (by simp)
  invFun f := f ∘ Fin.cast (by simp)
  left_inv f := by ext i; rfl
  right_inv f := by ext i; rfl

theorem pad_eq {α : Type} (f : Fin b → α) :
    Fin.append Fin.elim0 (Fin.append f Fin.elim0) = f ∘ Fin.cast (by simp) := by
  simp only [Fin.append_elim0, Fin.elim0_append]
  rfl

theorem pad_currents :
    Fin.append (0 : Fin 0 → R.PortCurrent) (Fin.append q (0 : Fin 0 → R.PortCurrent)) =
      q ∘ Fin.cast (by simp) := by
  rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _]
  exact pad_eq q

def trimCuts {n m n' m' : ℕ}
    {s₁ : Fin n → Bool} {s₂ : Fin m → Bool} {t₁ : Fin n' → Bool} {t₂ : Fin m' → Bool}
    {p₁ : Fin n → R.PortCurrent} {p₂ : Fin m → R.PortCurrent}
    {q₁ : Fin n' → R.PortCurrent} {q₂ : Fin m' → R.PortCurrent}
    (G : MarkedRectangularOperator R s₁ s₂ p₁ p₂)
    (aEq : n = n') (bEq : m = m')
    (typesIn : s₁ = t₁ ∘ Fin.cast aEq) (typesOut : s₂ = t₂ ∘ Fin.cast bEq)
    (currentIn : p₁ = q₁ ∘ Fin.cast aEq) (currentOut : p₂ = q₂ ∘ Fin.cast bEq) :
    MarkedRectangularOperator R t₁ t₂ q₁ q₂ := by
  subst n' m'
  subst s₁ s₂ p₁ p₂
  exact G

private theorem table_trimCuts {n m n' m' : ℕ}
    {s₁ : Fin n → Bool} {s₂ : Fin m → Bool} {t₁ : Fin n' → Bool} {t₂ : Fin m' → Bool}
    {p₁ : Fin n → R.PortCurrent} {p₂ : Fin m → R.PortCurrent}
    {q₁ : Fin n' → R.PortCurrent} {q₂ : Fin m' → R.PortCurrent}
    (G : MarkedRectangularOperator R s₁ s₂ p₁ p₂)
    (aEq : n = n') (bEq : m = m')
    (typesIn : s₁ = t₁ ∘ Fin.cast aEq) (typesOut : s₂ = t₂ ∘ Fin.cast bEq)
    (currentIn : p₁ = q₁ ∘ Fin.cast aEq) (currentOut : p₂ = q₂ ∘ Fin.cast bEq)
    (out : Fin m' → Colour) (input : Fin n' → Colour) :
    (trimCuts G aEq bEq typesIn typesOut currentIn currentOut).table out input =
      G.table (out ∘ Fin.cast bEq) (input ∘ Fin.cast aEq) := by
  subst n' m'
  subst s₁ s₂ p₁ p₂
  rfl

/-- The state beside the old packet with its empty input intervals removed. -/
def checkerboardPacketState
    (L : MarkedRectangularOperator R none u 0 p)
    (M : MarkedRectangularOperator R v v q q)
    (B : MarkedRectangularOperator R none w 0 s) :
    MarkedRectangularOperator R v packet q currents :=
  trimCuts (L.parallel (M.parallel B)) (by simp) rfl
    (pad_eq v) rfl pad_currents rfl

/-- The two anchors beside the old packet with its empty output intervals removed. -/
def checkerboardPacketAnchor
    (L : MarkedRectangularOperator R u none p 0)
    (M : MarkedRectangularOperator R v v q q)
    (B : MarkedRectangularOperator R w none s 0) :
    MarkedRectangularOperator R packet v currents q :=
  trimCuts (L.parallel (M.parallel B)) rfl (by simp)
    rfl (pad_eq v) rfl pad_currents

/-- The unique empty assignment has coefficient one. -/
def emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ := Matrix.of fun _ _ => 1

local notation "emptyChart" => emptyPacketChart

private def unitEnds {Y : Type} : Y ≃ Unit × (Y × Unit) where
  toFun y := ((),y,())
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨⟨⟩,y,⟨⟩⟩; rfl

private theorem chart_emptyEnds {Y : Type} (A : Matrix (Fin b → Colour) Y ℂ) :
    orderedProductChart emptyChart (orderedProductChart A emptyChart) =
      A.submatrix (ends b).symm unitEnds.symm := by
  ext pins ⟨⟨⟩,y,⟨⟩⟩
  obtain ⟨input,rfl⟩ := (ends b).surjective pins
  change orderedProductChart emptyChart (orderedProductChart A emptyChart) (ends b input) ((),y,()) =
    A ((ends b).symm (ends b input)) y
  rw [Equiv.symm_apply_apply]
  change orderedProductChart emptyChart (orderedProductChart A emptyChart)
    (input ∘ Fin.cast (by simp)) ((),y,()) = _
  rw [← pad_eq]
  unfold orderedProductChart
  change ((emptyChart ⊗ₖ (A ⊗ₖ emptyChart).submatrix (Fin.appendEquiv b 0).symm id).submatrix
    (Fin.appendEquiv 0 (b + 0)).symm id) ((Fin.appendEquiv 0 (b + 0))
      (Fin.elim0,(Fin.appendEquiv b 0) (input,Fin.elim0))) ((),y,()) = _
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]
  simp [emptyPacketChart]

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Y]

/-- The physical state is the ordered product of the two end states
and the middle identity. Its coefficient has their exact product scale. -/
theorem table_map_checkerboardPacketState
    (L : MarkedRectangularOperator R none u 0 p)
    (M : MarkedRectangularOperator R v v q q)
    (B : MarkedRectangularOperator R none w 0 s)
    (A : Matrix (Fin a → Colour) X ℂ) (J : Matrix (Fin b → Colour) Y ℂ)
    (C : Matrix (Fin c → Colour) Z ℂ) (embed : P.field.K →+* ℂ)
    (left : Matrix X Unit ℂ) (right : Matrix Z Unit ℂ) (i j k : P.field.K)
    (readL : L.table.map embed * (emptyChart : Matrix (Fin 0 → Colour) Unit ℂ) = embed i • (A * left))
    (readM : M.table.map embed * J = embed j • (J * (1 : Matrix Y Y ℂ)))
    (readB : B.table.map embed * (emptyChart : Matrix (Fin 0 → Colour) Unit ℂ) = embed k • (C * right)) :
    (checkerboardPacketState L M B).table.map embed * J =
      embed (i * (j * k)) •
        (orderedProductChart A (orderedProductChart J C) * checkerboardPacketInsert (Y := Y) left right) := by
  let G := L.parallel (M.parallel B)
  let K := orderedProductChart A (orderedProductChart J C)
  let I : Matrix Y Y ℂ := 1
  have inside := table_map_parallel_onChart M B embed J J emptyChart C I right j k readM readB
  have full := table_map_parallel_onChart L (M.parallel B) embed emptyChart A _ _
    left (I ⊗ₖ right) i (j * k) readL inside
  have placed : (checkerboardPacketState L M B).table.map embed =
      (G.table.map embed).submatrix id (ends b) := by
    ext y x
    change embed ((checkerboardPacketState L M B).table y x) = embed (G.table y (ends b x))
    exact congrArg embed (table_trimCuts G (by simp) rfl (pad_eq v) rfl pad_currents rfl y x)
  calc
    _ = (G.table.map embed * orderedProductChart emptyChart
        (orderedProductChart J emptyChart)).submatrix id unitEnds := by
      rw [placed, chart_emptyEnds]
      change (G.table.map embed).submatrix (Equiv.refl _) (ends b) * J =
        (G.table.map embed * J.submatrix (ends b).symm unitEnds.symm).submatrix (Equiv.refl _) unitEnds
      rw [Matrix.submatrix_mul _ _ _ (ends b) _ (ends b).bijective]
      have strip : (J.submatrix (ends b).symm unitEnds.symm).submatrix (ends b) unitEnds = J := by
        ext t y
        simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rw [strip]
    _ = _ := by
      rw [show G.table.map embed * orderedProductChart emptyChart
        (orderedProductChart J emptyChart) = embed (i * (j * k)) •
          (K * (left ⊗ₖ (I ⊗ₖ right))) from full]
      change embed (i * (j * k)) • (K * (left ⊗ₖ (I ⊗ₖ right))).submatrix id unitEnds = _
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
      rfl

omit [Fintype X] [Fintype Z] in
/-- The placed anchor uses the two end covectors in their own
orientation and keeps the old middle packet on the same cut. -/
theorem table_map_checkerboardPacketAnchor
    (L : MarkedRectangularOperator R u none p 0)
    (M : MarkedRectangularOperator R v v q q)
    (B : MarkedRectangularOperator R w none s 0)
    (A : Matrix (Fin a → Colour) X ℂ) (J : Matrix (Fin b → Colour) Y ℂ)
    (C : Matrix (Fin c → Colour) Z ℂ) (embed : P.field.K →+* ℂ)
    (left : Matrix Unit X ℂ) (right : Matrix Unit Z ℂ) (i j k : P.field.K)
    (readL : L.table.map embed * A = embed i • ((emptyChart : Matrix (Fin 0 → Colour) Unit ℂ) * left))
    (readM : M.table.map embed * J = embed j • (J * (1 : Matrix Y Y ℂ)))
    (readB : B.table.map embed * C = embed k • ((emptyChart : Matrix (Fin 0 → Colour) Unit ℂ) * right)) :
    (checkerboardPacketAnchor L M B).table.map embed * orderedProductChart A (orderedProductChart J C) =
      embed (i * (j * k)) • (J * checkerboardPacketProject (Y := Y) left right) := by
  let G := L.parallel (M.parallel B)
  let K := orderedProductChart A (orderedProductChart J C)
  let I : Matrix Y Y ℂ := 1
  have inside := table_map_parallel_onChart M B embed J J C emptyChart I right j k readM readB
  have full := table_map_parallel_onChart L (M.parallel B) embed A emptyChart _ _
    left (I ⊗ₖ right) i (j * k) readL inside
  have placed : (checkerboardPacketAnchor L M B).table.map embed =
      (G.table.map embed).submatrix (ends b) id := by
    ext y x
    change embed ((checkerboardPacketAnchor L M B).table y x) = embed (G.table (ends b y) x)
    exact congrArg embed (table_trimCuts G rfl (by simp) rfl (pad_eq v) rfl pad_currents y x)
  calc
    _ = (G.table.map embed * K).submatrix (ends b) id := by
      rw [placed, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
      rfl
    _ = _ := by
      rw [show G.table.map embed * K = embed (i * (j * k)) •
        (orderedProductChart emptyChart (orderedProductChart J emptyChart) *
          (left ⊗ₖ (I ⊗ₖ right))) from full, chart_emptyEnds]
      change embed (i * (j * k)) •
        ((J.submatrix (ends b).symm unitEnds.symm) * (left ⊗ₖ (I ⊗ₖ right))).submatrix (ends b) id = _
      rw [Matrix.submatrix_mul _ _ _ unitEnds _ unitEnds.bijective]
      rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator
