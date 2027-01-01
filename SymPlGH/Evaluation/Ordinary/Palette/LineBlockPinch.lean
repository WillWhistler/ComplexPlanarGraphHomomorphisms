module

public import SymPlGH.Evaluation.Ordinary.Palette.LineExtraPinch
public import SymPlGH.Evaluation.Frames.WordIntertwine

/-!
# The aggregate probe passes a neutral block of lines

Lemma 17.9 (a whole block of fields is natural exactly when its total transport is trivial, and so
is every collected neutral word, its total transport on the aggregate and on the code being
trivial). The matrix of the block of the lines of `words w` is
the product state of the lines beside the identity of the even strand, read on the realized word by
a flat reassociation (`lineExtraMat_block`, `blockEquiv`, generated: `blockEquiv_mem`). The product
state is a block of letters for the aggregate probe whose transport is the product of the probe
charges of the lines (`lineProbeLetter`); when that product is trivial (the block is neutral for
the probe charge), the aggregate probe passes the state (`probeBlock_natural`), hence the block
(`pinchPasses_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Symmetric
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter lineTransport
  lineProbeCharge oddProbeTransportsCommute_lift)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- A sum over `Fin 1 × β` of `f p.1 * g p.2 * h p.2` is `f 0` times the sum of `g * h`. -/
theorem sum_fin_one_prod {β : Type} [Fintype β] (f : Fin 1 → ℂ) (g h : β → ℂ) :
    ∑ p : Fin 1 × β, f p.1 * g p.2 * h p.2 = f 0 * ∑ p', g p' * h p' := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A sum over the base of the strand letter. -/
theorem sum_even_base (n : ℕ) (a c : Fin n) (u : Unit) :
    ∑ p : Fin n × Unit, ((1 : Matrix (Fin n) (Fin n) ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ)) a p.1 * (1 : Matrix Unit Unit ℂ) u p.2 *
      (if p.1 = c then (1 : ℂ) else 0) = 1 * (if a = c then 1 else 0) := by
  rw [Fintype.sum_prod_type]
  simp [Matrix.one_apply]

/-- The entries of `ofEquiv e * (S ⊗ₖ 1)` after the inverse left unitor are `S` at the first
    component of `e.symm y`, times the indicator that its second component is `w`. -/
theorem block_rhs_apply {σ α β : Type} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]
    [DecidableEq β] (e : σ × α ≃ β) (S : Matrix σ Unit ℂ) (y : β) (w : α) :
    (ofEquiv e * ((S ⊗ₖ (1 : Matrix α α ℂ)) * (ofEquiv (Equiv.uniqueProd α Unit))ᴴ)) y w =
      S (e.symm y).1 () * (if (e.symm y).2 = w then 1 else 0) := by
  rw [ofEquiv_mul, Matrix.submatrix_apply, ofEquiv_adj, mul_ofEquiv, Matrix.submatrix_apply]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, id]

/-- For `B = 1`, the entries of `A * R * Bᴴ` are `∑ p, A y p * R p w`. -/
theorem block_lhs {β γ α : Type} [Fintype γ] [Fintype α] [DecidableEq α] (A : Matrix β γ ℂ)
    (R : Matrix γ α ℂ) (B : Matrix α α ℂ) (hB : B = 1) (y : β) (w : α) :
    (A * R * Bᴴ) y w = ∑ p, A y p * R p w := by
  subst hB
  rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_apply]

/-- The chart of the strand letter tensored with the unit is the identity. -/
theorem even_chart_one (n : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (1 : Matrix Unit Unit ℂ) = 1 := by
  rw [Matrix.one_mul, Matrix.one_kronecker_one]

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- The letters of the block of a list of lines. -/
abbrev blockLetters (l : List (LineLetter L.period)) :
    List (ProbeLetter (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt)) (liftAtoms L P.frt)) :=
  l.map (lineProbeLetter P)

/-- The realized word of a collected block with the even strand. -/
abbrev blockWord (l : List (LineLetter L.period)) : Word Unit :=
  rL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]))

/-- **The flat reassociation** of the word of the product state followed by the even strand onto the
realized word of the block. -/
def blockEquiv : ∀ l : List (LineLetter L.period),
    Index (fun _ : Unit => L.order) (probeBlockWord (blockLetters P l)) × (Fin L.order × Unit) ≃
      Index (fun _ : Unit => L.order) (blockWord P words l)
  | [] => Equiv.uniqueProd (Fin L.order × Unit) Unit
  | _ :: l => (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (blockEquiv l))

/-- The reassociation is generated. -/
theorem blockEquiv_mem : ∀ l : List (LineLetter L.period),
    ofEquiv (blockEquiv P words l) ∈ (codeAlphabet (triangleDataOfLift L P.hdiag)
      (codePK (liftAtoms L P.frt))).homSpan
        (.tensor (probeBlockWord (blockLetters P l)) (.tensor (.letter ()) .empty)) (blockWord P words l)
  | [] => (codeAlphabet _ _).unitL_mem (.tensor (.letter ()) .empty)
  | ℓ :: l => by
    have ih := blockEquiv_mem l
    have e : ofEquiv (blockEquiv P words (ℓ :: l)) =
        ((1 : Matrix (Index (fun _ : Unit => L.order) (palLineWord P ℓ))
          (Index (fun _ : Unit => L.order) (palLineWord P ℓ)) ℂ) ⊗ₖ ofEquiv (blockEquiv P words l)) *
          ofEquiv (Equiv.prodAssoc _ _ _) :=
      (ofEquiv_trans _ _).symm.trans
        (congrArg (· * _) (SymPlGH.Evaluation.Frames.WordOpening.one_kronecker_ofEquiv _).symm)
    exact (congrArg (· ∈ _) e).mpr ((codeAlphabet _ _).comp_mem ((codeAlphabet _ _).assoc_mem _ _ _)
      ((codeAlphabet _ _).tensor_mem ((codeAlphabet _ _).one_mem _) ih))

/-- The entries of the chart of a block against the coordinate of the even strand. -/
theorem blockChart_sum : ∀ (l : List (LineLetter L.period))
    (y : Index (fun _ : Unit => L.order) (blockWord P words l)) (c : Fin L.order),
    ∑ p, chartL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])) y p *
        (if blockAP P l p = c then (1 : ℂ) else 0) =
      probeBlockState (blockLetters P l) ((blockEquiv P words l).symm y).1 *
        (if ((blockEquiv P words l).symm y).2.1 = c then 1 else 0)
  | [], ⟨a, u⟩, c => sum_even_base L.order a c u
  | ℓ :: l, ⟨a, y⟩, c => by
    change ∑ p : Fin 1 × Index (pdim P) (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])),
        iotaL P (some (CompiledLetter.line ℓ.1 ℓ.2)) a p.1 *
          chartL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])) y p.2 *
          (if blockAP P l p.2 = c then (1 : ℂ) else 0) =
      palLineState P ℓ a () * probeBlockState (blockLetters P l) ((blockEquiv P words l).symm y).1 *
        (if ((blockEquiv P words l).symm y).2.1 = c then 1 else 0)
    have h1 := sum_fin_one_prod (β := Index (pdim P) (roleWord (l.map CompiledLetter.ofLine ++
      [CompiledLetter.even])))
      (fun i => iotaL P (some (CompiledLetter.line ℓ.1 ℓ.2)) a i)
      (fun p' => chartL P words (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])) y p')
      (fun p' => if blockAP P l p' = c then (1 : ℂ) else 0)
    have h2 := blockChart_sum l y c
    have h3 := iotaL_line P ℓ a 0
    have h4 : palLineState P ℓ a () * (probeBlockState (blockLetters P l) ((blockEquiv P words l).symm y).1 *
        (if ((blockEquiv P words l).symm y).2.1 = c then (1 : ℂ) else 0)) =
      palLineState P ℓ a () * probeBlockState (blockLetters P l) ((blockEquiv P words l).symm y).1 *
        (if ((blockEquiv P words l).symm y).2.1 = c then 1 else 0) := (mul_assoc _ _ _).symm
    have h5 := (h1.trans (congrArg₂ (· * ·) h3 h2)).trans h4
    exact h5

/-- **The matrix of a block of lines**: the product state of the lines beside the even strand, read
on the realized word by the flat reassociation. -/
theorem lineExtraMat_block (w : W) :
    lineExtraMat P words (LineExtra.block w) =
      ofEquiv (blockEquiv P words (words w)) *
        (((Matrix.of fun s (_ : Unit) => probeBlockState (blockLetters P (words w)) s :
            Matrix (Index (fun _ : Unit => L.order) (probeBlockWord (blockLetters P (words w)))) Unit ℂ) ⊗ₖ
          (1 : Matrix (Fin L.order × Unit) (Fin L.order × Unit) ℂ)) *
          (ofEquiv (Equiv.uniqueProd (Fin L.order × Unit) Unit))ᴴ) := by
  ext y xv
  obtain ⟨x, v⟩ := xv
  change Fin L.order at x
  change Unit at v
  have L1 := congrArg (fun G => (chartL P words (roleWord (CompiledRole.output words (CompiledRole.block w))) *
      G * (chartL P words (roleWord (CompiledRole.block (N := L.period) w).input))ᴴ) y (x, v))
    (read_block P words w trivial)
  have L2 := block_lhs (chartL P words (roleWord ((words w).map CompiledLetter.ofLine ++
      [CompiledLetter.even])))
    (Matrix.of fun y' (x' : Fin L.order × Unit) => if blockAP P (words w) y' = x'.1 then (1 : ℂ) else 0)
    (chartL P words (roleWord [CompiledLetter.even])) (even_chart_one L.order) y (x, v)
  have L3 := blockChart_sum P words (words w) y x
  have R1 := block_rhs_apply (blockEquiv P words (words w))
    (Matrix.of fun s (_ : Unit) => probeBlockState (blockLetters P (words w)) s :
      Matrix (Index (fun _ : Unit => L.order) (probeBlockWord (blockLetters P (words w)))) Unit ℂ) y (x, v)
  have e : (if ((blockEquiv P words (words w)).symm y).2.1 = (x : Fin L.order) then (1 : ℂ) else 0) =
      (if ((blockEquiv P words (words w)).symm y).2 = ((x, v) : Fin L.order × Unit) then 1 else 0) :=
    if_congr ⟨fun h => Prod.ext h (Subsingleton.elim _ _), fun h => congrArg Prod.fst h⟩ rfl rfl
  exact L1.trans (L2.trans (L3.trans ((congrArg (_ * ·) e).trans R1.symm)))

/-- The transport of a block of lines is the product of their probe charges. -/
theorem blockTransport_eq_prod : ∀ (l : List (LineLetter L.period)) {X : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hX : X ∈ probeComm (liftAtoms L P.frt)),
    probeBlockTransport (blockLetters P l) X =
      ((l.map (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)).prod ⟨X, hX⟩ :
        Matrix (Fin L.order) (Fin L.order) ℂ)
  | [], _, _ => rfl
  | ℓ :: l, X, hX => by
    have ih := blockTransport_eq_prod l ((lineProbeLetter P ℓ).mem X hX)
    have hc : Commute (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ)
        (l.map (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨ℓ', _, rfl⟩ := List.mem_map.mp hg
        exact TypedRecord.lineProbeCharge_commute L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
          (oddProbeTransportsCommute_lift L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀) ℓ ℓ'
    change probeBlockTransport (blockLetters P l) ((lineProbeLetter P ℓ).transport X) = _
    rw [ih, List.map_cons, List.prod_cons, hc.eq]
    rfl

/-- **The aggregate probe passes a block of lines of trivial total probe charge** (Lemma 17.9). -/
theorem pinchPasses_block (w : W)
    (hneutral : ((words w).map (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)).prod = 1) :
    ProjPasses (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt))
      (pinchChannel (liftAtoms L P.frt)) (lineExtraMat P words (LineExtra.block w)) := by
  have hS := (probeBlock_natural (blockLetters P (words w)) (fun X hX => by
    rw [blockTransport_eq_prod P (words w) hX, hneutral]; rfl)).1
  have hlam : ProjPasses (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt)) (pinchChannel (liftAtoms L P.frt))
      (X := .tensor (.letter ()) .empty) (Y := .tensor .empty (.tensor (.letter ()) .empty))
      (ofEquiv (Equiv.uniqueProd (Fin L.order × Unit) Unit))ᴴ :=
    projPasses_of_natural _ (lift_natR L P.hdiag P.scale P.frt
      ((codeAlphabet _ _).read_mem (.adjoint (.unitL _))))
  have hR := projPasses_of_natural (pinchChannel (liftAtoms L P.frt))
    (lift_natR L P.hdiag P.scale P.frt (blockEquiv_mem P words (words w)))
  refine (congrArg (ProjPasses (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt))
    (pinchChannel (liftAtoms L P.frt))) (lineExtraMat_block P words w)).mpr ?_
  exact (hlam.comp (hS.tensor_right _)).comp hR

end SymPlGH.Evaluation.Ordinary.Palette
