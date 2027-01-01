module

public import SymPlGH.Decision.Compile.Bal.OrdPal.OrdinarySkel

/-!
# The representatives of a certificate in row form

The representatives of a certificate in row form are the leaves `u_a : 1 → T_a` of its layout (`Shape.layout`, the
second component of a `RowsLayout`), each with the letter codes of its string `T_a`. `LeafBound NR LR s` says that the
shape `s` has a layout with at most `NR` leaves, each on a string of at most `LR` letters. The completed certificate
of the ordinary branch at a skeleton has the layout `ordLay`, whose leaves are those of the literal table, one string
`A^{len b}` for each leaf `b` (`leafBound_ordShape`). `SkelSupplyQ` is the listed data of a branch (`SkelSupply`)
together with a property of the completed shapes, and `skelSupplyQ_ordRows_sps` gives it at the ordinary branch with
the bound of the leaves of the table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Branch
open SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded

universe u v

/-- **The representatives of a shape in row form**: a layout with at most `NR` leaves, each on a string of at most
`LR` letters. -/
def LeafBound (NR LR : ℕ) (s : Shape) : Prop :=
  ∃ lay : RowsLayout, s.layout RowsLayout = some lay ∧ lay.2.1.length ≤ NR ∧ ∀ x ∈ lay.2.1, x.2.2.length ≤ LR

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

/-- **The listed data of a branch with a property `Q` of the completed shapes**: `SkelSupply`, where moreover every
completed shape `s₀.extend tl extra` has the property `Q`. -/
def SkelSupplyQ (prm : PairInts) (bnd : SkelInts → ℕ) (valid : Shape → Bool)
    (tests : Shape → List TestSpec) (Env : List ℝ → Prop) (Q : Shape → Prop) : Prop :=
  ∃ (hs : List DSlot) (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)),
    (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1) ∧
    hs.length + Gs.length ≤ prm.2.2.2.2.1 ∧ (∀ h ∈ hs, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1) ∧
    ∀ (s₀ : Shape) (A₀ : ℕ → FM), SkelFacts G R D hz prm bnd hs Gs s₀ A₀ →
      ∃ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) ∧
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ prm.2.2.2.2.2.2 ∧
        valid (s₀.extend tl extra).fillUniv = true ∧
        (∀ L, Env L → (s₀.extend tl extra).fillUniv.Lits L (s₀.extendA A₀ tl)) ∧
        (s₀.extend tl extra).fillUniv.Extra (s₀.extendA A₀ tl) ∧
        RepSem G R D hz (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) (tests (s₀.extend tl extra).fillUniv) ∧
        Q (s₀.extend tl extra)

end Corner

section Supply

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0} {prm : PairInts}
  {bnd : SkelInts → ℕ} {c : SheetCode} [NeZero (nCls c)] {L : List ℝ} {T : OrdLitTableAt pf c L}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

/-- **The representatives of the completed ordinary certificate** are the leaves of the literal table. -/
theorem leafBound_ordShapeAt (RT : OrdRealTableAt pf G R D hz T Gs) (hk : 0 < F.k) {s₀ : Shape} {A₀ : ℕ → FM}
    (hF : SkelFacts G R D hz prm bnd (ordDeclAt pf c L T.J) Gs s₀ A₀) (rin : ℕ → FM) {NR LR : ℕ}
    (hnl : T.nl ≤ NR) (hlen : ∀ b < T.nl, T.len b ≤ LR) :
    LeafBound NR LR (s₀.extend (ordTlAt pf RT hF hk rin) (ordExtraAt pf RT hF hk rin)) := by
  refine ⟨ordLayAt pf RT s₀, Shape.layout_of_extra (l := _) rfl, ?_, ?_⟩
  · simp only [ordLayAt, ordLayoutAt, List.length_map, List.length_range]; exact hnl
  · intro x hx
    simp only [ordLayAt, ordLayoutAt, List.mem_map, List.mem_range] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    simp only [List.length_replicate]
    exact hlen b hb

open SymPlGH.Assembly SymPlGH.Decision.Replica SymPlGH.GHStatement SymPlGH.Decision.Bounded in
/-- **The listed data of the ordinary branch at every skeleton, with its representatives** (`skelSupply_ordRows`,
with `LeafBound` for the leaves of the table). -/
theorem skelSupplyQ_ordRowsAt (RT : OrdRealTableAt pf G R D hz T Gs) (hk : 0 < F.k)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : (ordDeclAt pf c L T.J).length + Gs.length ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDeclAt pf c L T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf L) (Shape.lnum x.2.2 i j))
    {q : ℕ} (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) (hFRT : (EdgeProblem.ordinary P).FRT)
    (hd : Denotes c (.ordinary P))
    (hnat : ∀ b < T.nl, ∀ M, CornerRd G R D hz (olc (List.replicate (T.len b) RT.codeA)) [RT.codeA, RT.codeA] M →
      fmul (qOfAt pf c * qOfAt pf c) (fsz G R D hz [RT.codeA, RT.codeA]) 1 RT.dec
        (fmul (fsz G R D hz [RT.codeA, RT.codeA]) (fsz G R D hz (olc (List.replicate (T.len b) RT.codeA))) 1 M
          (ordRinAt pf RT b)) ∈ Submodule.span ℂ (mixedReads (ordLAt pf c) (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt pf c))
            (posRep (ordDegAt pf c) (nCls c)) (ordNative P c)))
    (hnorm : ∀ (s₀ : Shape) (A₀ : ℕ → FM) (hF : SkelFacts G R D hz prm bnd (ordDeclAt pf c L T.J) Gs s₀ A₀),
      tyNorm (.list Prog.slotT) ((ordTlAt pf RT hF hk (ordRinAt pf RT)).map DSlot.entry) +
        tyNorm (.list Prog.extraT) (ordExtraAt pf RT hF hk (ordRinAt pf RT)) ≤ prm.2.2.2.2.2.2)
    {more : SheetCode → Shape → RowsLayout → Ids}
    {hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2} (hm : more = ordMoreAt pf)
    {NR LR : ℕ} (hnlQ : T.nl ≤ NR) (hlenQ : ∀ b < T.nl, T.len b ≤ LR) :
    SkelSupplyQ G R D hz prm bnd (rowsValid (ordDataAt pf more hmore) c) (rowsTests (ordDataAt pf more hmore) c) (· = L)
      (LeafBound NR LR) := by
  refine ⟨ordDeclAt pf c L T.J, Gs, hGs, hcnt, hW, fun s₀ A₀ hF => ?_⟩
  refine ⟨ordTlAt pf RT hF hk (ordRinAt pf RT), ordExtraAt pf RT hF hk (ordRinAt pf RT), boxed_ordTlAt pf RT hF hk _, hnorm s₀ A₀ hF,
    rowsValid_ordShapeAt pf RT hF hk _ hm hlen h2, fun L' hL' => ?_, extra_ordShapeAt pf RT hF hk _ (fun _ _ => rfl),
    repSem_ordShapeAt pf RT hF hk _ P hS hFRT hd (fun _ _ => rfl) hnat, leafBound_ordShapeAt pf RT hk hF _ hnlQ hlenQ⟩
  rw [hL']
  exact lits_ordShapeAt pf RT hF hk _ hpal

open SymPlGH.Decision.Replica in
/-- **The listed data of the ordinary branch with its representatives, at a table of specifications**
(`skelSupply_ordRows_sps`). -/
theorem skelSupplyQ_ordRows_spsAt {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf)))
    (RT : OrdRealTableAt pf G R D hz T Gs) (hk : 0 < F.k)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : (ordDeclAt pf c L T.J).length + Gs.length ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDeclAt pf c L T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1) {NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT)
    (hext : extBound ordDataT (ordExtEAt pf c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataBAt pf c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf L) (Shape.lnum x.2.2 i j))
    {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (hS : (SymPlGH.Assembly.EdgeProblem.ordinary P).IsSheet)
    (hFRT : (SymPlGH.Assembly.EdgeProblem.ordinary P).FRT) (hd : Denotes c (.ordinary P))
    (hnat : ∀ b < T.nl, ∀ M, CornerRd G R D hz (olc (List.replicate (T.len b) RT.codeA)) [RT.codeA, RT.codeA] M →
      fmul (qOfAt pf c * qOfAt pf c) (fsz G R D hz [RT.codeA, RT.codeA]) 1 RT.dec
        (fmul (fsz G R D hz [RT.codeA, RT.codeA]) (fsz G R D hz (olc (List.replicate (T.len b) RT.codeA))) 1 M
          (ordRinAt pf RT b)) ∈ Submodule.span ℂ (mixedReads (ordLAt pf c) (SymPlGH.Decision.Arithmetic.mixedExp (ordLAt pf c))
            (posRep (ordDegAt pf c) (nCls c)) (ordNative P c)))
    {LR : ℕ} (hlenQ : ∀ b < T.nl, T.len b ≤ LR) :
    SkelSupplyQ G R D hz prm bnd ((sps .ordinaryOdd).valid c) ((sps .ordinaryOdd).tests c) (· = L)
      (LeafBound NL LR) := by
  rw [hsps, rowsSpec_valid, rowsSpec_tests]
  exact skelSupplyQ_ordRowsAt pf (more := ordMoreAt pf) (hmore := ordMore_computableAt pf) RT hk hGs hcnt hW hlen h2 hpal P hS hFRT
    hd hnat (fun _ _ hF => (ordExt_size_leAt pf RT hk hF hW hnl hlen h2 hlit).trans hext) rfl hnl hlenQ

end Supply

end SymPlGH.Paper.OddMomentSharp
