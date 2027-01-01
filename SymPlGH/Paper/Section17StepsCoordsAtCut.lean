module

public import SymPlGH.Paper.Section17CoordsAt
public import SymPlGH.Paper.Section17StepsOddGenerator

/-!
# Lemma 17.17 (the coordinates are matrices) at every fermionic cut

At the fibres of the cut over which the records are assembled (the quantifiers of `CutFermionSharedG`), with the
face labels the pairs `J₀` and the simple wires `S_b = P (b, 0)`:

* (C1)–(C4), the zero space of `A₀` between different face labels, and (C5′) for every letter (`coords_at`);
* **every coordinate space has finite dimension**, for every wire `Y` and face labels `a`, `b` (the even part
  `S_a → Y ⊗ S_b` and the odd part `S_a → (Y ⊗ f) ⊗ S_b`);
* **the coordinate space of the part of grade `t` of the colour wire between `a` on its left and `c` on its right is
  zero unless `c = g_t · a`**, for the action `g_t ·` of the grade on the face labels (`FermionCutShared.gtr`), in both
  parts;
* **the odd generator `f`**: its space has no even part; between two different face labels it is zero; between `b`
  and `b` it is spanned by the unit vector `o_b = i (q₀^* ⊗ 1)`; and the coordinates of the passage of `f` through any
  wire `Y` send `o_b ⊗ x` to `(-1)^s x ⊗ o_c` for `x` of parity `s` between `b` and `c` (17.odd-passage), with the
  map (C2) of two wires side by side (`J01`, `J10`, `J11`).

The sign agrees with the print (the proof of Lemma 17.17, "The space of `f`": the left side is `i x`, and
`x ⊗ o_c = -i x` for `s = 1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EdgeCut

open SymPlGH.Paper.EdgeMirrorCut SymPlGH.Paper.CoordsMatrices SymPlGH.Paper.Section17Steps

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity ZChart)
open SymPlGH.Algebra.Super (gradingOp)
open SymPlGH.Algebra.SuperStar
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Statement

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

/-- **The clauses of Lemma 17.17 beyond (C1)–(C5′)** at the shared data `sh` of the records at the cut. -/
def CoordsClauses {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    (cg : ℂ) (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) {Gl : Type} [Group Gl] [MulAction Gl J₀]
    (gtr : Fin D → Gl) : Prop :=
  (∀ (Y : DaggerKaroubi d.toComplexDagger) (a b : J₀),
    FiniteDimensional ℂ (Coord0 Pl Y a b) ∧ FiniteDimensional ℂ (Coord1 Pl fo Y a b)) ∧
  (∀ (t : Fin D) (a c : J₀) (s : Bool), c ≠ gtr t • a →
    R.fibreMor Pl (cg • SymPlGH.Evaluation.Ordinary.Palette.statePinA _ _ R O₀ t) (a, false) (c, s) = 0) ∧
  (∀ (a b : J₀) (u : Coord0 Pl fo a b), u = 0) ∧
  (∀ (a b : J₀), a ≠ b → ∀ u : Coord1 Pl fo fo a b, u = 0) ∧
  (∀ (b : J₀) (u : Coord1 Pl fo fo b b), ∃ c : ℂ, u = c • oddVec Pl ε b) ∧
  (∀ b : J₀, oddVec Pl ε b ≫ (DaggerKaroubi.monoidalDagger d).adjoint (oddVec Pl ε b) = 𝟙 _) ∧
  (∀ (Y : DaggerKaroubi d.toComplexDagger) (b c : J₀) (x : Coord0 Pl Y b c),
    passF1 Bf (J10 Bf (oddVec Pl ε b) x) = J01 x (oddVec Pl ε c)) ∧
  (∀ (Y : DaggerKaroubi d.toComplexDagger) (b c : J₀) (x : Coord1 Pl fo Y b c),
    passF0 Bf (J11 Bf (oddVec Pl ε b) x) = -(J11 Bf x (oddVec Pl ε c)))

include Mv in
theorem coordsClauses_of {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    (cg : ℂ) (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) {Gl : Type} [Group Gl] [MulAction Gl J₀]
    (gtr : Fin D → Gl)
    (hgr : Pl.PairGradeSupport (fun t => cg • SymPlGH.Evaluation.Ordinary.Palette.statePinA _ _ R O₀ t) gtr) :
    CoordsClauses (Pl := Pl) R O₀ cg Bf gtr := by
  refine ⟨fun Y a b => ⟨inferInstance, inferInstance⟩, fun t a c s hc => ?_, coord0_odd_eq_zero Mv Bf,
    fun a b hab u => coord1_odd_eq_zero (ε := ε) hab u, coord1_odd_span Mv, oddVec_unit Mv,
    fun Y b c x => odd_passage_even Bf x, fun Y b c x => odd_passage_odd Bf Mv x⟩
  refine GeneratedReading.fibreMor_eq_zero_of_pairSupport R Pl (sh := fun a => gtr t • a) ?_ s hc
  intro a' c' s' u hne
  exact hgr t a' c' false s' u hne

without_info_trees
/-- **The shared data of the records at the cut with Lemma 17.17 at its fibres**: the shared data with (C1)–(C4),
the zero space of `A₀` between different face labels and (C5′) (`CoordsShared`), together with the clauses
`CoordsClauses` at the grade action `gtr` of the shared data. -/
def CoordsFull {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (SymPlGH.Evaluation.Ordinary.Palette.mulReadA _ _ R) (SymPlGH.Evaluation.Ordinary.Palette.unitReadA _ _ R) M eu)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Dk : ℕ} (cg : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) : Type 1 :=
  (cs : CoordsShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) ×
    PLift (letI := cs.1.instGl1; letI := cs.1.instGl4; CoordsClauses (Pl := Pl) R O₀ cg Bf cs.1.gtr)

without_info_trees
/-- Lemma 17.17 at the fibres of the shared data of the records at the cut, from `CoordsShared`. -/
def coordsFull_of {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (SymPlGH.Evaluation.Ordinary.Palette.mulReadA _ _ R) (SymPlGH.Evaluation.Ordinary.Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (cs : CoordsShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) :
    CoordsFull R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c) :=
  ⟨cs, ⟨letI := cs.1.instGl1; letI := cs.1.instGl4; coordsClauses_of R Mv O₀ cg Bf cs.1.gtr cs.1.hgrS⟩⟩

end Statement

open Lean Meta Elab Tactic in
/-- Closes `Nonempty (CoordsFull …)` from `Nonempty (CoordsShared …)`: applies `coordsFull_of`, with the arguments of
the type of the given data, inside the given `Nonempty`. -/
local elab "finish_full " hsh:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  unless gty.isAppOfArity ``Nonempty 1 do throwError "finish_full: goal is not Nonempty: {gty}"
  let hshE := mkFVar (← getFVarId hsh)
  let nty := (← instantiateMVars (← inferType hshE)).consumeMData
  unless nty.isAppOfArity ``Nonempty 1 do throwError "finish_full: not a Nonempty: {nty}"
  let α := nty.appArg!
  let mut sty := α.consumeMData
  for _ in [:12] do
    if sty.getAppFn.isConstOf ``CoordsShared then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.getAppFn.isConstOf ``CoordsShared do
    throwError "finish_full: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let a := sty.getAppArgs
  let β := gty.appArg!
  let u ← getLevel α
  let v ← getLevel β
  let f ← withLocalDeclD `cs α fun cs =>
    mkLambdaFVars #[cs] (mkApp2 (mkConst ``Nonempty.intro [v]) β
      (mkAppN (mkConst ``coordsFull_of) (a ++ #[cs])))
  goal.assign (ShareCommon.shareCommon' (mkAppN (mkConst ``Nonempty.elim [u]) #[α, gty, hshE, f]))
  replaceMainGoal []

section Top

attribute [local instance] SymPlGH.Evaluation.Symmetric.CodeOpeningData.OpenedGrades.group
  SymPlGH.Evaluation.Symmetric.CodeOpeningData.OpenedGrades.fintype

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option hygiene false in
local notation "Pd" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Wd" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

without_info_trees
/-- **Lemma 17.17 at every fermionic cut.** At every presentation with a nonzero moment at an odd degree and at
the quantifiers of `CutFermionSharedG` (opening datum, braided cut fermion over a neutral fermion label, super
points of the neutral sector at the cut), the shared data of the records exist with, at their fibres: (C1)–(C4),
the zero space of `A₀` between different face labels and (C5′) for every letter (`coords_at`); every coordinate
space of finite dimension; the coordinate space of the part of grade `t` of the colour wire between `a` and `c`
zero unless `c = g_t · a`; and the odd generator clauses with the sign `(-1)^s` of (17.odd-passage). -/
theorem coords_full_at :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@CoordsFull q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hc := coords_at Lf hdiag scale frt hr₀ hrh₀ hW₀
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  note_app h := (hc) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
  finish_full h

end Top

end SymPlGH.Paper.EdgeCut
