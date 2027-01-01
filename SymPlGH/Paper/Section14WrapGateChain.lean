module

public import SymPlGH.Even.Direct.GateRange
public import SymPlGH.Paper.Section14WrapReadSplit

/-!
# Range or kill along the layers of a gate (Lemmas 14.23, 14.34 and 14.37)

For the injectivity of `Ω` in Rule 2 (Lemma 14.51) the readers `E` of the output of a gate either factor through its
value, `E (U Z) = E`, or kill it, `E U = 0` (`Dich`). This passes down the layers of a gate: a layer `V` whose readers
`E_o` at its output see only the readers `E_m` at its input (`E_o V E_m = E_o V`), and which itself factors or is killed
(`LayerOK`), carries the dichotomy of the map before it to the composite (`dich_comp`). A layer squaring the readers
with a right inverse is such a layer (`layerOK_of_square`), and readers at a subset of the positions of the summed
readers of selected words give the dichotomy for the summed readers (`dich_selOn_of_selAtO`). Tensor products with
identities carry both (`dich_tensor_id_left`, `dich_tensor_id_right`, `layerOK_tensor_id_left`,
`layerOK_tensor_id_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Chain

variable {K : Type} [CommRing K] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- **The readers factor through the map or kill it.** -/
def Dich (E : Matrix α α K) (U : Matrix α β K) : Prop :=
  (∃ Z : Matrix β α K, E * (U * Z) = E) ∨ E * U = 0

/-- **A layer seeing only the readers of its input, factoring or killed.** -/
def LayerOK (Eo : Matrix α α K) (V : Matrix α β K) (Em : Matrix β β K) : Prop :=
  Eo * V * Em = Eo * V ∧ Dich Eo V

/-- **The dichotomy passes a layer** seeing only the readers of its input, factoring or killed. -/
theorem dich_comp {Eo : Matrix α α K} {V : Matrix α β K} {Em : Matrix β β K} {U : Matrix β γ K}
    (hV : LayerOK Eo V Em) (hU : Dich Em U) : Dich Eo (V * U) := by
  obtain ⟨hsq, hd⟩ := hV
  rcases hd with ⟨W, hW⟩ | hk
  · rcases hU with ⟨Z, hZ⟩ | hk'
    · refine Or.inl ⟨Z * W, ?_⟩
      calc Eo * (V * U * (Z * W)) = Eo * V * Em * (U * Z) * W := by rw [hsq]; simp only [Matrix.mul_assoc]
        _ = Eo * V * Em * W := by rw [Matrix.mul_assoc (Eo * V) Em, hZ]
        _ = Eo := by rw [hsq, Matrix.mul_assoc, hW]
    · refine Or.inr ?_
      rw [← Matrix.mul_assoc, ← hsq, Matrix.mul_assoc, hk', Matrix.mul_zero]
  · exact Or.inr (by rw [← Matrix.mul_assoc, hk, Matrix.zero_mul])

/-- **A layer squaring the readers with a right inverse** sees only the readers of its input and factors. -/
theorem layerOK_of_square [DecidableEq α] {Eo : Matrix α α K} {V : Matrix α β K} {Em : Matrix β β K} (hsq : V * Em = Eo * V)
    (hEm : Em * Em = Em) (hW : ∃ W : Matrix β α K, V * W = 1) : LayerOK Eo V Em := by
  refine ⟨?_, ?_⟩
  · rw [← hsq, Matrix.mul_assoc, hEm]
  · obtain ⟨W, hW⟩ := hW
    exact Or.inl ⟨W, by rw [hW, Matrix.mul_one]⟩

/-- **A layer killed by the readers** sees only the readers of its input. -/
theorem layerOK_of_kill {Eo : Matrix α α K} {V : Matrix α β K} (Em : Matrix β β K) (hk : Eo * V = 0) :
    LayerOK Eo V Em :=
  ⟨by rw [hk, Matrix.zero_mul], Or.inr hk⟩

/-- **A layer with a right inverse whose readers see only those of its input** sees only them and factors. -/
theorem layerOK_of_rightInv [DecidableEq α] {Eo : Matrix α α K} {V : Matrix α β K} {Em : Matrix β β K}
    (hsq : Eo * V * Em = Eo * V) (hW : ∃ W : Matrix β α K, V * W = 1) : LayerOK Eo V Em := by
  refine ⟨hsq, ?_⟩
  obtain ⟨W, hW⟩ := hW
  exact Or.inl ⟨W, by rw [hW, Matrix.mul_one]⟩

/-- **The dichotomy passes to readers absorbing the readers.** -/
theorem dich_of_absorb {E E' : Matrix α α K} {U : Matrix α β K} (habs : E' * E = E') (hd : Dich E U) : Dich E' U := by
  rcases hd with ⟨Z, hZ⟩ | hk
  · exact Or.inl ⟨Z, by rw [← habs, Matrix.mul_assoc, hZ]⟩
  · exact Or.inr (by rw [← habs, Matrix.mul_assoc, hk, Matrix.mul_zero])

/-- **Layers seeing only the readers of their inputs compose.** -/
theorem layerOK_comp {Eo : Matrix α α K} {V₂ : Matrix α β K} {Em : Matrix β β K}
    {V₁ : Matrix β γ K} {Ei : Matrix γ γ K} (h₂ : LayerOK Eo V₂ Em) (h₁ : LayerOK Em V₁ Ei) :
    LayerOK Eo (V₂ * V₁) Ei := by
  refine ⟨?_, dich_comp h₂ h₁.2⟩
  calc Eo * (V₂ * V₁) * Ei = Eo * V₂ * Em * V₁ * Ei := by rw [h₂.1]; simp only [Matrix.mul_assoc]
    _ = Eo * V₂ * (Em * V₁ * Ei) := by simp only [Matrix.mul_assoc]
    _ = Eo * (V₂ * V₁) := by rw [h₁.1, ← Matrix.mul_assoc, h₂.1]; simp only [Matrix.mul_assoc]

end Chain

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The dichotomy of the summed readers of selected words from readers at a subset of their positions.** -/
theorem dich_selOn_of_selAtO (laws : R.Laws) (v : List (Fin R.letters)) (P : SelOver R v → Prop)
    (o : ℕ → Option ℕ) (h : ∀ s, P s → SubPos v (R.posOf s.1) o) {β : Type} [Fintype β]
    {U : Matrix (R.Reg × WordIdx R.letterDim v) β L.K} (hd : Dich (R.selAtO laws v o) U) :
    Dich (R.selOn laws v P) U :=
  dich_of_absorb (R.selOn_mul_selAtO laws v P o h) hd

/-- **The dichotomy passes a tensor product with an identity first map.** -/
theorem dich_tensor_id_left (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ) (p : ℕ → Option ℕ)
    (h : Dich (R.selAtO laws v' p) (R.unitOf laws g ℓ.2.2)) :
    Dich (R.selAtO laws (w ++ v') (R.appendPosO w (fun _ => none) p))
      (R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ) := by
  rcases h with h | h
  · exact Or.inl (R.exists_factor_sel_tensor_id_left laws w g ℓ hc p h)
  · exact Or.inr (R.kill_sel_tensor_id_left laws w g ℓ hc p h)

/-- **The dichotomy passes a tensor product with an identity second map.** -/
theorem dich_tensor_id_right (laws : R.Laws) {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ) (p : ℕ → Option ℕ)
    (h : Dich (R.selAtO laws v p) (R.unitOf laws f ℓ.2.1)) :
    Dich (R.selAtO laws (v ++ w) (R.appendPosO v p fun _ => none))
      (R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ) := by
  rcases h with h | h
  · exact Or.inl (R.exists_factor_sel_tensor_id_right laws f w ℓ hc p h)
  · exact Or.inr (R.kill_sel_tensor_id_right laws f w ℓ hc p h)

/-- **A layer seeing only the readers of its input passes a tensor product with an identity first map.** -/
theorem layerOK_tensor_id_left (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ) (p q : ℕ → Option ℕ)
    (h : LayerOK (R.selAtO laws v' q) (R.unitOf laws g ℓ.2.2) (R.selAtO laws u' p)) :
    LayerOK (R.selAtO laws (w ++ v') (R.appendPosO w (fun _ => none) q))
      (R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ) (R.selAtO laws (w ++ u') (R.appendPosO w (fun _ => none) p)) := by
  refine ⟨?_, dich_tensor_id_left laws w g ℓ hc q h.2⟩
  rw [R.selAtO_append_none_left laws, R.selAtO_append_none_left laws, R.unitOf_tensor_id_left laws w g ℓ hc,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [← passOnR_eq_passOn, passOnR_mul, h.1]

/-- **A layer seeing only the readers of its input passes a tensor product with an identity second map.** -/
theorem layerOK_tensor_id_right (laws : R.Laws) {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ) (p q : ℕ → Option ℕ)
    (h : LayerOK (R.selAtO laws v q) (R.unitOf laws f ℓ.2.1) (R.selAtO laws u p)) :
    LayerOK (R.selAtO laws (v ++ w) (R.appendPosO v q fun _ => none))
      (R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ) (R.selAtO laws (u ++ w) (R.appendPosO u p fun _ => none)) := by
  refine ⟨?_, dich_tensor_id_right laws f w ℓ hc q h.2⟩
  rw [R.selAtO_append_none_right laws, R.selAtO_append_none_right laws, R.unitOf_tensor_id_right laws f w ℓ hc,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [← firstOnR_eq_firstOn, firstOnR_mul, h.1]

/-- Readers at optional positions of one letter commute. -/
theorem readerAtO_comm (laws : R.Laws) (a : Fin R.letters) (x y : Option ℕ) :
    R.readerAtO a x * R.readerAtO a y = R.readerAtO a y * R.readerAtO a x := by
  cases x with
  | none => simp [readerAtO]
  | some m =>
    cases y with
    | none => simp [readerAtO]
    | some m' =>
      change R.readerAt a m * R.readerAt a m' = R.readerAt a m' * R.readerAt a m
      rw [R.readerAt_mul laws, R.readerAt_mul laws]
      by_cases e : m = m'
      · subst e; rfl
      · simp [e, Ne.symm e]

/-- The product of two readings at optional positions, letter by letter. -/
theorem selAtO_mul_selAtO_split (laws : R.Laws) (a : Fin R.letters) (u : List (Fin R.letters))
    (o o' : ℕ → Option ℕ) :
    R.selAtO laws (a :: u) o * R.selAtO laws (a :: u) o' =
      firstOn (R.readerAtO a (o 0) * R.readerAtO a (o' 0)) (WordIdx R.letterDim u) *
        passOn (R.refPassage laws a) (R.selAtO laws u (fun k => o (k + 1)) *
          R.selAtO laws u (fun k => o' (k + 1))) := by
  have hl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
      R.selAtO laws u (fun k => o (k + 1)) = R.selAtO laws u (fun k => o (k + 1)) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) :=
    fun x => R.selAtO_leftLinear laws u _ x
  have hcomm := R.firstOn_passOn_comm (W := WordIdx R.letterDim u) (R.refPassage laws a)
    (R.readerAtO_rightLin laws a (o' 0)) hl
  simp only [selAtO]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (passOn _ _), ← hcomm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (firstOn (R.readerAtO a (o 0)) _), firstOn_mul, passOn_mul]

/-- **Readings at optional positions commute.** -/
theorem selAtO_comm (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (o o' : ℕ → Option ℕ),
    R.selAtO laws u o * R.selAtO laws u o' = R.selAtO laws u o' * R.selAtO laws u o
  | [], _, _ => by simp [selAtO]
  | a :: u, o, o' => by
      rw [selAtO_mul_selAtO_split laws a u o o', selAtO_mul_selAtO_split laws a u o' o, readerAtO_comm laws,
        selAtO_comm laws u]

/-- **A reading absorbs a reading at a subset of its positions.** -/
theorem selAtO_absorb (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (o o' : ℕ → Option ℕ),
    (∀ k < u.length, o' k = none ∨ o' k = o k) → R.selAtO laws u o * R.selAtO laws u o' = R.selAtO laws u o
  | [], _, _, _ => by simp [selAtO]
  | a :: u, o, o', h => by
      rw [selAtO_mul_selAtO_split laws a u o o', selAtO_absorb laws u _ _
        (fun k hk => h (k + 1) (by simp; omega))]
      have h0 : R.readerAtO a (o 0) * R.readerAtO a (o' 0) = R.readerAtO a (o 0) := by
        rcases h 0 (by simp) with h0 | h0
        · rw [h0]; exact Matrix.mul_one _
        · rw [h0]
          cases o 0 with
          | none => exact Matrix.mul_one _
          | some m =>
            change R.readerAt a m * R.readerAt a m = R.readerAt a m
            rw [R.readerAt_mul laws]
            simp
      rw [h0]
      rfl

/-- **Readings reading one position at different numbers kill each other.** -/
theorem selAtO_mul_selAtO_eq_zero (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (o o' : ℕ → Option ℕ) (k : ℕ),
    k < u.length → ∀ m m', o k = some m → o' k = some m' → m ≠ m' →
      R.selAtO laws u o * R.selAtO laws u o' = 0
  | [], _, _, _, hk, _, _, _, _, _ => absurd hk (by simp)
  | a :: u, o, o', k, hk, m, m', hm, hm', hne => by
      rw [selAtO_mul_selAtO_split laws a u o o']
      rcases k with _ | k
      · have h0 : R.readerAtO a (o 0) * R.readerAtO a (o' 0) = 0 := by
          rw [hm, hm']
          change R.readerAt a m * R.readerAt a m' = 0
          rw [R.readerAt_mul laws]
          simp [hne]
        rw [h0]
        have hz : firstOn (0 : Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K)
            (WordIdx R.letterDim u) = 0 := by
          ext ⟨i, y, w⟩ ⟨b, z, x⟩
          simp [firstOn]
        rw [hz, Matrix.zero_mul]
      · rw [selAtO_mul_selAtO_eq_zero laws u _ _ k (by simp at hk; omega) m m' hm hm' hne]
        have h2 : onSecond (Fin (R.letterDim a)) (0 : Matrix (R.Reg × WordIdx R.letterDim u)
            (R.Reg × WordIdx R.letterDim u) L.K) = 0 := by
          ext ⟨y, p⟩ ⟨y', q⟩
          simp [onSecond]
        rw [passOn, h2, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
