module

public import SymPlGH.Paper.OddMomentShapesPoint

/-!
# The listed data at the one-dimensional frame, with the representatives

`frame_ordSupply_gen` and `pointSkelSupply_of_table` with the bound `LeafBound` of the representatives of the
completed shapes: the leaves of the literal table, at most `NL` of them, each on a string of at most `LR` letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Replica
open SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger OrderedCoordinateMatrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.FrameCat SymPlGH.Evaluation.Structural
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded
open SymPlGH.Evaluation.Ordinary hiding wlen
open SymPlGH.Assembly SymPlGH.Decision.Branch
open SymPlGH.FiniteType SymPlGH.Decision.ReplicaDatum
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open PlanarHom SymPlGH SymPlGH.GHStatement
open SymPlGH.Evaluation.Parity
open SymPlGH.Decision.Arithmetic (mixedExp)
open scoped Matrix Kronecker

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

open SymPlGH.Algorithm.Language

section TableSupply

variable {U : FrameCat.Input} {S : Word Unit} {Ξ : Type}
  {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens) o hp)
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)
  {Pc : Word.Mat U.F₁.dim S S}

open SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType in
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates) in
/-- **The listed data of the ordinary branch at a range of the corner over one summand, at given integers**: as
`frame_ordSupply`, at any frame input whose alphabet is the frame alphabet of the mixed replica (no condition on the
frame letters), and at integers `prm` and an index bound `bnd` that bound the generators, the declared slots, the
leaves and the extension: the realized layer of a literal table (`exists_ordRealTable`) whose leaves are the
flat matrices of generated columns of the words `A^n` (`frame_leaf_cols`) reads into the native span
(`replica_hnat`), so the ordinary rows have their listed data at every skeleton within the integers of the branch
(`skelSupply_ordRows_sps`). -/
theorem frame_ordSupply_genQAt (hcn : CutNatural Xs gens Pc) (hc : CentralUnit (tcDagger Xs gens) o)
    [Subsingleton (towerSum Xs gens o L).ι] (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _)
    (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (hLp : ∀ W : Word (Bool ⊕ κ), (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).map
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p =
      CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.X) hp hV)
    (hLq : ∀ W : Word (Bool ⊕ κ),
      cornerProjT (real (fun _ : Bool ⊕ κ => L) W) = (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    (hLπ : (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).map (cornerUnderHom (𝟙 L)).hom.f =
      CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV)
    (hLR : mat (CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV) =
      mat (CornerBim.rightP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV))
    {c : SheetCode} {Lv : List ℝ} [NeZero (nCls c)] (T : OrdLitTableAt pf c Lv)
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOfAt pf c))
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    (hrow : ∀ ρ ∈ oRowsAt pf c T.nl, ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
        (canonL (List.replicate (rowLen T.len ρ) ())), f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate (rowLen T.len ρ) ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate (T.len (T.leaf ρ)) ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
            (canonL (List.replicate (T.len (T.leaf ρ)) ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (T.len (T.leaf ρ)) ()))) f = T.coef ρ)
    (hcup : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 0 ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 0 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 0 ()))) f = palValAt pf c Lv 12)
    (hpj : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ()))) f =
          fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J))
    {J : FM} {pv : ∀ k, Word.Mat U.alph.dim .empty (palLeafWordAt pf c k)}
    {cup : Word.Mat U.alph.dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpvm : ∀ k, pv k ∈ U.alph.homSpan .empty (palLeafWordAt pf c k))
    (hcupm : cup ∈ U.alph.homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (palLeafWordAt pf c k)) finOneEquiv.symm (pv k) =
      leafPrimAt pf c Lv J k)
    (hcupv : matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (.tensor (.letter ()) (.letter ())))
      finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hTleaf : ∀ b < T.nl, ∃ (x : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = wlen (x.word (palLeafWordAt pf c)) ∧
      leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J (palLeafWordAt pf c) x)
    {prm : PairInts} {bnd : SkelInts → ℕ} {NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hTlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT)
    (hgen : ∀ X Y : Word (Bool ⊕ κ), (∃ n m : ℕ, X = lwA (.inr iA) n ∧ Y = lwA (.inr iA) m ∧
      (n + m ≤ 4 ∨ ∃ ρ ∈ oRowsAt pf c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ)) →
        (leaves X).length + (leaves Y).length ≤ prm.2.2.2.1)
    (hcnt : (ordDeclAt pf c Lv T.J).length + ((oRowsAt pf c T.nl).length + 2) ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDeclAt pf c Lv T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1)
    (hext : extBound ordDataT (ordExtEAt pf c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataBAt pf c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {r₀ : ℕ} {c₀ : ℂ}
    (hFa : U.alph = frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀) (P : SymPlGH.GHStatement.Presentation q)
    (hS : (EdgeProblem.ordinary P).IsSheet) (hF : (EdgeProblem.ordinary P).FRT) (hd : Denotes c (.ordinary P))
    (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lf.replicaMat R).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, SymPlGH.Evaluation.Parity.liftMoment (Lf.replicaMat R) a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e : Fin (q ^ R.d) ≃ (Fin (ordDegAt pf c) → Fin q))
    (Jc : Fin (Lf.replicaMat R).order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam Ms X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, Jc ((Lf.replicaMat R).rowClass X) = π₀ ∘ e X)
    (J₁ : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃
      (Fin (ordDegAt pf c) → Fin (nCls c))) (hJ₁ : HEq J₁ Jc)
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (J₁ x t : ℕ)))
    {sps : Branch → BranchSpec} (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf)))
    {LR : ℕ} (hlenQ : ∀ b < T.nl, T.len b ≤ LR) :
    SkelSupplyQ (cornerFunctor Fo hl).ranges Rm D hz prm bnd ((sps .ordinaryOdd).valid c)
      ((sps .ordinaryOdd).tests c) (· = Lv) (LeafBound NL LR) := by
  refine (exists_ordRealTableAt pf Fo hl L idxL D w hcn hc hLB hA hLp hLq hw hLπ hLR T e1 hz hrow hcup hpj).elim
    fun Gs h => h.elim fun RT hRT => ?_
  have hleaf := frame_leaf_colsAt pf L idxL hA e1 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) hpvm
    hcupm hpv hcupv hTleaf
  have hnat := replica_hnat_alphAt pf (hdiag := hdiag) (scale := scale) (frt := frt) Fo hl L idxL D w hFa P c hr₀ hrh₀ hc₀ hW₀ hσ hroot e Jc hMr hπ₀ hπ₀s hπr hA e1 J₁ hJ₁ hJ
    hc.ne_zero hz RT hRT.1 hRT.2.1 hRT.2.2.1 hleaf
  exact skelSupplyQ_ordRows_spsAt pf hsps RT (refFrobenius_k_pos (pos_of_cornerLink hl hc.ne_zero) Fo)
    (fun g hg => hgen _ _ (hRT.2.2.2.2 g hg))
    (by rw [hRT.2.2.2.1]; exact hcnt) hW hlen h2
    (NL := NL) (LT := LT) hnl hTlit hext hpal P hS hF hd hnat hlenQ

end TableSupply
section Point

open SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.GHStatement
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : OrdinaryFRT M) (R : Lf.ReplicaDigits) {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
  (Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀) (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ)

/-- The detector of grade zero at the one-dimensional frame. -/
local notation "Zr" => zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
  (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- The generator of the family: the colour wire. -/
local notation "Sr" => pointGens Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The frame input with no frame letters. -/
local notation "Ur" => pointInput Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The colour wire as an object of `Tc`. -/
local notation "Yr" => frameStrandTc _ _ _ Sr (pointStrand_mem Lf hdiag scale frt R Dr hlin r₀ c₀)

set_option hygiene false in
/-- The compressed strand as a range of the corner of `o`. -/
local notation "Lc" => incl (Corner.dagger (d := tcDagger Zr Sr) (o := o)) (Pair.cmp o (incl (tcDagger Zr Sr) Yr))

/-- The replica lift. -/
local notation "Lr" => Lf.replicaMat R

/-- The frame alphabet of the replica. -/
local notation "Fr" => frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀

/-- **The listed data of the ordinary branch at the one-dimensional frame from a literal table** (Theorem 43.9,
Steps 2 and 3): as `replicaSkelSupply_of_table`, at the frame input with no frame letters and at integers `prm` and an
index bound `bnd` that bound the generators, the declared slots, the leaves and the extension:
for a literal table whose leaves are multiples of the literal values of leaf expressions on the palette states,
generated matrices natural for the aggregate detector of the replica lift that read, in the numbering `e` of the
letter, as the coefficients of the rows, the cup of `A` and `J J^†`, the bounds of the leaves, and the native reading
data of the replica (the entries `hMr`, the classes `π₀` of the rows, the class chart `Jc`), the ordinary rows have
their listed data at every central unit component of `Tc` at the frame ambient of the replica (`frame_ordSupply` at
the compressed strand). -/
theorem pointSkelSupply_of_tableQAt {c : SheetCode} {Lv : List ℝ} [NeZero (nCls c)] {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) (T : OrdLitTableAt pf c Lv)
    (e : Fin ((scalarAlphabet (Lr).order).dim ()) ≃ Fin (qOfAt pf c)) {J : FM}
    {pv : ∀ k, Word.Mat (scalarAlphabet (Lr).order).dim .empty (palLeafWordAt pf c k)}
    {cup : Word.Mat (scalarAlphabet (Lr).order).dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpvm : ∀ k, pv k ∈ (Fr).homSpan .empty (palLeafWordAt pf c k))
    (hcupm : cup ∈ (Fr).homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum e (palLeafWordAt pf c k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
    (hcup : matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hTleaf : ∀ b < T.nl, ∃ (x : SymPlGH.Decision.Spaces.LeafExpr) (μ : ℂ), μ ≠ 0 ∧
      T.len b = SymPlGH.Decision.Spaces.Fibres.wlen (x.word (palLeafWordAt pf c)) ∧
      leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J (palLeafWordAt pf c) x)
    (hrow : ∀ ρ ∈ oRowsAt pf c T.nl, ∃ Mρ : Word.Mat (scalarAlphabet (Lr).order).dim
        (canonL (List.replicate (T.len (T.leaf ρ)) ())) (canonL (List.replicate (rowLen T.len ρ) ())),
      (liftAggDetector Lr (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mρ) ∧ Mρ ∈ (Fr).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum e (canonL (List.replicate (T.len (T.leaf ρ)) ()))) Mρ = T.ketBra.coef ρ)
    (hcupM : ∃ Mc : Word.Mat (scalarAlphabet (Lr).order).dim (canonL (List.replicate 0 ()))
        (canonL (List.replicate 2 ())),
      (liftAggDetector Lr (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mc) ∧ Mc ∈ (Fr).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 0 ()))) Mc = palValAt pf c Lv 12)
    (hpjM : ∃ Mp : Word.Mat (scalarAlphabet (Lr).order).dim (canonL (List.replicate 2 ()))
        (canonL (List.replicate 2 ())),
      (liftAggDetector Lr (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mp) ∧ Mp ∈ (Fr).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 2 ()))) Mp =
        fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J))
    {prm : PairInts} {bnd : SkelInts → ℕ} {NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hTlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT)
    (hgen : ∀ {κ : Type} (iA : κ) (X Y : Word (Bool ⊕ κ)), (∃ n m : ℕ, X = lwA (.inr iA) n ∧
      Y = lwA (.inr iA) m ∧ (n + m ≤ 4 ∨ ∃ ρ ∈ oRowsAt pf c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ)) →
        (leaves X).length + (leaves Y).length ≤ prm.2.2.2.1)
    (hcnt : (ordDeclAt pf c Lv T.J).length + ((oRowsAt pf c T.nl).length + 2) ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDeclAt pf c Lv T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1)
    (hext : extBound ordDataT (ordExtEAt pf c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataBAt pf c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) (hF : (EdgeProblem.ordinary P).FRT)
    (hd : Denotes c (.ordinary P)) (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lr).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0) {σ : ℂ} (hσ : σ ≠ 0)
    (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e' : Fin (q ^ R.d) ≃ (Fin (ordDegAt pf c) → Fin q)) (Jc : Fin (Lr).order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam M X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e' X t) (e' Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, Jc ((Lr).rowClass X) = π₀ ∘ e' X)
    (hJ : ∀ x, (e x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (Jc x t : ℕ)))
    {LR : ℕ} (hlenQ : ∀ b < T.nl, T.len b ≤ LR) :
    PointSkelSupplyQ Lf hdiag scale frt R Dr hlin r₀ c₀ sps bnd prm c Lv (LeafBound NL LR) := by
  intro o _ hc r V hV hp hl D κ hκ Rm hunit
  refine (hunit ()).elim fun i hi => hi.elim fun w hw => ?_
  have := point_strand_single Lf hdiag scale frt R Dr hlin r₀ c₀ o
  have hA := point_strand_word Lf hdiag scale frt R Dr hlin r₀ c₀ o PUnit.unit i
  rw [← eqIdx_symm_trans_trans (Ur).F₁.dim hA e] at hrow hcupM hpjM hpv hcup
  exact frame_ordSupply_genQAt pf (hdiag := hdiag) (scale := scale) (frt := frt) (cornerRefFrobenius hV) hl Lc PUnit.unit D w
    (cutNatural_zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
      (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)
      (replicaProbe_code Lf hdiag scale frt R Dr hlin r₀ c₀) Sr) hc
    (point_strand_under_p Lf hdiag scale frt R Dr hlin r₀ c₀ o) hA
    (cmp_towerR_map_real hl Lc hc.central Yr rfl) (cmp_real_p Lc Yr rfl) hw.1
    (map_cornerUnder_cmp (realization Ur) hl hc.central Yr)
    (congrArg mat (leftP_eq_rightP_tc (realization Ur) hl hc.central Yr)) T.ketBra ((eqIdx (Ur).F₁.dim hA).trans e)
    id_zeroRangeOf (fun ρ hρ => replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ (hrow ρ hρ))
    (replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ hcupM)
    (replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ hpjM) hpvm hcupm hpv hcup hTleaf hnl
    hTlit (hgen i) hcnt hW hlen h2 hext hpal rfl P hS hF hd hr₀ hrh₀ hc₀ hW₀ hσ hroot e' Jc hMr hπ₀ hπ₀s hπr ((eqIdx (Ur).F₁.dim hA).trans Jc)
    (heq_eqIdx_trans (Ur).F₁.dim hA Jc) (fun x => hJ _) hsps hlenQ

end Point
end SymPlGH.Paper.OddMomentSharp
