module

public import SymPlGH.Decision.Bounded.PairShapeB
public import SymPlGH.Decision.Bounded.BlockQueries
public import SymPlGH.Decision.Bounded.JointCorner
public import SymPlGH.Decision.Compile.Bal.SkelBal
public import SymPlGH.Decision.Compile.Bal.DetectorBranchC
public import SymPlGH.Decision.Compile.Bal.SkelCoverBal
public import SymPlGH.Decision.Spaces.Graded.SharpPairG

/-!
# The bounded pair theorem on skeletons (Section 44)

Sections 43 and 44 with Theorem 45.2 and Section 43:
`PairShapeDataC pairNorm pairBnd`, and `PairShapeDataB pairNorm pairBnd` as its case of a scalar-simple unit. The
unit need not be simple: the bounded sharp data are built from the jointly faithful ordinary readings of the at most
`k²` simple summands of the unit (`exists_jointRead`). From pair data with `n` self-dual generators realized with at
most `p` coordinates, central letters with at most `p²`, a reference of dimension at most `k ≤ p`, declared slots `hs` and
generators `Gs` of the whole category with at most `dG` leaves, at most `cnt` of them, the skeleton is the shape
of the bounded sharp data (Lemma 43.8) read in the balanced word category of the bimodule realization, with the
declared slots in place of its constant slots (`declShape`) and all pairs of words of depth at most
`hLeaves pB0` as queries. It carries the facts a branch may use (`SkelFacts`, `bim_declFacts`): the letter table,
the actions, the checks of the symmetry, the index bound `pairBnd`, the queries of the block tests and the
readings of the encoding blocks. Every extension of it by further slots and identities within the budget has
size at most `pairNorm` (`tyNorm_extend_le`) and its completion by the universal diagram lists has the balanced
word category as a model in which every listed term reads a map of the realized category (`SkelModel`).
The skeleton can be built from given sharp data (`pair_shapeData_coreExt`); when `Gs` contains the generators of
these data, every generator of the plain calculus of the skeleton is read by a generator of the whole category
(`SkelCover`, `bim_declFactsC`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)
open SymPlGH.Algorithm.Language SymPlGH.Decision.Spaces.Graded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-! ### Sizes -/

/-- The norm of a concatenated list is the sum of the norms. -/
theorem tyNorm_list_append (a : Ty) (l₁ l₂ : List a.denote) :
    tyNorm (.list a) (l₁ ++ l₂) = tyNorm (.list a) l₁ + tyNorm (.list a) l₂ := by
  show ((l₁ ++ l₂).map fun y => tyNorm a y + 1).sum =
    (l₁.map fun y => tyNorm a y + 1).sum + (l₂.map fun y => tyNorm a y + 1).sum
  rw [List.map_append, List.sum_append]

/-- **The size of an extension** is the size of the shape plus those of the appended slots and identities. -/
theorem tyNorm_extend (s : Shape) (hs : s.extra = []) (tl : List DSlot) (extra : List (List MTok × List MTok)) :
    tyNorm Prog.shapeT (s.extend tl extra) =
      tyNorm Prog.shapeT s + (tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := s
  have h11 : a11 = [] := hs
  subst h11
  show tyNorm Prog.shapeT (a1, a2, a3 ++ tl.map DSlot.entry, a4, a5, a6, a7, a8, a9, a10, extra, a12, a13, a14) =
    tyNorm Prog.shapeT (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, [], a12, a13, a14) + _
  rw [tyNorm_shape, tyNorm_shape]
  dsimp only
  rw [tyNorm_list_append, tyNorm_nil]
  omega

/-- **The size of an extension of a shape within the parameters with no further identities.** -/
theorem tyNorm_extend_le {s : Shape} {B L E : ℕ} (hW : s.Within ⟨B, L, 0⟩) (hs : s.extra = [])
    (tl : List DSlot) (extra : List (List MTok × List MTok))
    (hE : tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ E) :
    tyNorm Prog.shapeT (s.extend tl extra) ≤ shapeNorm ⟨B, L, E⟩ := by
  rw [tyNorm_extend s hs]
  have h := tyNorm_le_shapeNorm hW
  simp only [shapeNorm] at h ⊢
  omega

/-- The numbers of a shape with another matrix list. -/
theorem tyMax_strip_withME (s : Shape) (m : List (ℕ × ℕ × Option (List (List SymPlGH.Decision.Run.NumC))))
    (ex : List (List MTok × List MTok)) {B : ℕ} (hs : tyMax Prog.shapeT (Shape.strip s) ≤ B)
    (hm : tyMax (.list Prog.slotT) (m.map fun t => (t.1, t.2.1, (none : Option (List (List SymPlGH.Decision.Run.NumC)))))
      ≤ B) :
    tyMax Prog.shapeT (Shape.strip (s.withME m ex)) ≤ B := by
  have h1 := le_tyMax_fst (.list .nat) (.prod .nat (.prod (.list Prog.slotT) restT)) (Shape.strip s)
  have h2 := le_tyMax_snd (.list .nat) (.prod .nat (.prod (.list Prog.slotT) restT)) (Shape.strip s)
  have h21 := le_tyMax_fst .nat (.prod (.list Prog.slotT) restT) (Shape.strip s).2
  have h22 := le_tyMax_snd .nat (.prod (.list Prog.slotT) restT) (Shape.strip s).2
  have h222 := le_tyMax_snd (.list Prog.slotT) restT (Shape.strip s).2.2
  refine tyMax_prod_le (h1.trans hs) (tyMax_prod_le ((h21.trans h2).trans hs) (tyMax_prod_le hm ?_))
  exact h222.trans (h22.trans (h2.trans hs))

/-- **The index bound of the bounded pair theorem**: the bound `pBf` of the integers `(n, p, k, dG, cnt)`. -/
def pairBnd (x : SkelInts) : ℕ := pBf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

/-- The skeleton bound `pairBnd` of the bounded pair theorem is computable. -/
theorem pairBnd_computable : Computable pairBnd := by
  have hBf : Computable fun x : PairInts => pBf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 :=
    Primrec.nat_add.to_comp.comp pB0_computable (qBound_primrec.to_comp.comp (Computable.const 2)
      (hLeaves_primrec.to_comp.comp pB0_computable))
  have hemb : Primrec fun x : SkelInts => ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, 0, 0) : PairInts) :=
    Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.pair (Primrec.const 0) (Primrec.const 0))))))
  exact (hBf.comp hemb.to_comp).of_eq fun x => rfl

/-- **The index bound of the bounded pair theorem with queries up to `dM` letters**: `pB0` and the bound of all
queries of depth at most `hLeaves (pB0 + dM)`, so that the block tests of every layout of words of at most `dM` letters
are among the queries. At `dM = 0` it is `pairBnd`. -/
def pairBndT (dM : ℕ) (x : SkelInts) : ℕ :=
  pB0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 + qBound 2 (hLeaves (pB0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 + dM))

/-- **The size bound of the bounded pair theorem with queries up to `dM` letters.** At `dM = 0` it is `pairNorm`. -/
def pairNormT (dM : ℕ) (x : PairInts) : ℕ := shapeNorm ⟨pairBndT dM x.skel, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩

/-- The index bound `pairBndT` is computable in the length `dM` and the integers. -/
theorem pairBndT_computable : Computable fun y : ℕ × SkelInts => pairBndT y.1 y.2 := by
  have hemb : Primrec fun x : SkelInts => ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, 0, 0) : PairInts) :=
    Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.pair (Primrec.const 0) (Primrec.const 0))))))
  have hB : Computable fun y : ℕ × SkelInts => pB0 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 :=
    (pB0_computable.comp (hemb.to_comp.comp Computable.snd)).of_eq fun _ => rfl
  exact (Primrec.nat_add.to_comp.comp hB (qBound_primrec.to_comp.comp (Computable.const 2)
    (hLeaves_primrec.to_comp.comp (Primrec.nat_add.to_comp.comp hB Computable.fst)))).of_eq fun _ => rfl

/-- The size bound `pairNormT` is computable in the length `dM` and the integers. -/
theorem pairNormT_computable : Computable fun y : ℕ × PairInts => pairNormT y.1 y.2 := by
  have hs : Computable fun y : ℕ × PairInts => ((y.1, y.2.skel) : ℕ × SkelInts) := by
    have h : Primrec fun x : PairInts => x.skel :=
      Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))
    exact Computable.fst.pair (h.to_comp.comp Computable.snd)
  have hl : Computable fun y : ℕ × PairInts => y.2.2.2.2.2.2.1 :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd)))))).to_comp
  have he : Computable fun y : ℕ × PairInts => y.2.2.2.2.2.2.2 :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd)))))).to_comp
  exact (shapeNorm_computable.comp ((pairBndT_computable.comp hs).pair (hl.pair he))).of_eq fun _ => rfl

/-! ### The skeleton in the bimodule realization -/

section Bim

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (hs : List DSlot) (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))

/-- The constant maps standing for the declared slots: identities of the empty word. -/
def declConsts : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) :=
  hs.map fun _ => ⟨.empty, .empty, 𝟙 _⟩

/-- There is one declared constant per slot. -/
theorem length_declConsts : (declConsts R D hs).length = hs.length := by simp [declConsts]

/-- Both words of every declared constant are one-leaf words. -/
theorem nlv_declConsts : ∀ g ∈ declConsts R D hs, nlv g.1 = 1 ∧ nlv g.2.1 = 1 := by
  intro g hg
  simp only [declConsts, List.mem_map] at hg
  obtain ⟨_, -, rfl⟩ := hg
  exact ⟨rfl, rfl⟩

local notation "SKb" => balSkel (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz)
  (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) []

include hbs in
/-- **The skeleton of sharp data in the bimodule realization with declared slots** (Theorem 45.2; Sections 43 and 44):
for sharp data with conjugate cups passing the checks of the word
lemma with symmetric spaces `𝒮` whose spaces `H` are all maps at symmetric length at most `Lb`, generators `Gs`
whose encodings stay within that length, and a skeleton all of whose numbers are at most `B₀`, the declared
shape with the queries `allQ 2 (hLeaves B₀)` carries the facts `SkelFacts` with any index bound `bnd` above
`B₀ + qBound 2 (hLeaves B₀)`, and every extension of it within the budget has size at most
`shapeNorm ⟨bnd, litN, extraN⟩` and a model of its completion (`SkelModel`); when the generators `Gs` contain the
generators of the sharp data, every generator of the plain calculus of the skeleton is read by a generator of the
whole category (`SkelCover`). The queries are all pairs of words of depth at most `Dq ≥ hLeaves B₀`; they contain the
queries of the block tests of every layout whose words have at most `dM` letters when `dM + B₀ + 1 ≤ Dq`
(`QueriesUpTo`), and the index bound `bnd` lies above `B₀ + qBound 2 Dq`. -/
theorem bim_declFactsC {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
    {sg₀ : List (Σ U V : Word Bool, real D U ⟶ real D V)} (hcups : sg = cupsList r s ++ sg₀)
    (hc : ConjugateCups C d D r s) (hx : s ≫ Z.hb true (D false) = r)
    (𝒮 : SymmetricSpaces D d) (h : AppendChecks 𝒮 bs (centralPassages R Z) E (listGens sg))
    (hsg : ∀ g ∈ sg, g.2.2 ∈ 𝒮.S g.1 g.2.1)
    (eb Lb : ℕ) (heb : 1 ≤ eb) (hE : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ eb)
    (hH : ∀ i U j V, wlen U + wlen V ≤ Lb → H 𝒮 bs i U j V = ⊤)
    (hG : ∀ g ∈ Gs, eb * (wlen g.1 + wlen g.2.1) ≤ Lb)
    (prm : PairInts) (bnd : SkelInts → ℕ) {B₀ : ℕ} (hW : (SKb).WithinB B₀)
    (hhs : ∀ x ∈ hs, x.Within prm.2.2.2.1 prm.2.2.2.2.2.1) (hdB : prm.2.2.2.1 ≤ B₀)
    (Dq : ℕ) (hDq : hLeaves B₀ ≤ Dq) (hbnd : B₀ + qBound 2 Dq ≤ bnd prm.skel) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM), SkelFacts G R D hz prm bnd hs Gs s₀ A₀ ∧
      (∀ dM, dM + B₀ + 1 ≤ Dq → QueriesUpTo s₀ dM) ∧
      ((∀ g ∈ sharpList (centralPassages R Z) E bs sg [true, false] Finset.univ.toList (lidxOf bs hbs), g ∈ Gs) →
        SkelCover s₀ A₀) ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ x ∈ tl, Boxed x.1 x.2.1 x.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ prm.2.2.2.2.2.2 →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ shapeNorm ⟨bnd prm.skel, prm.2.2.2.2.2.1, prm.2.2.2.2.2.2⟩ ∧
        SkelModel G R D hz (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) := by
  have hlen := length_declConsts R D hs
  have hdl : 2 ≤ (bimDims G R D z).length := by simp [bimDims]
  have hT0 : tyMax Prog.shapeT (Shape.strip ((SKb).shape.withQueries [])) ≤ B₀ :=
    Skel.tyMax_strip_le hW (by simp [tyMax])
  have hcov := Model.covers_allQ (balDt_matches (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) []) hT0 hDq
  have hok := (balShape_symChecks_cups (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hcups hc hx (allQ 2 Dq)).1
  -- the index bound
  have hbound : tyMax Prog.shapeT (Shape.strip (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq))) ≤ bnd prm.skel := by
    refine (tyMax_strip_withME _ _ _ (Skel.tyMax_strip_le (hW.mono (Nat.le_add_right B₀ (qBound 2 Dq)))
      ((tyMax_allQ_le 2 _).trans (Nat.le_add_left _ _))) ?_).trans hbnd
    refine tyMax_list_le ?_ ?_
    · rw [List.length_map, length_declMats (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs hlen]
      have := hW.nslots
      omega
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
        have h1 := (hhs x hx).1
        have h2 := (hhs x hx).2.1
        simp only [tyMax, DSlot.entry, Option.elim]
        omega
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop ht)
        have := hW.sizes u hu
        simp only [tyMax, Option.elim]
        omega
  have hqs : ∀ d', d' + B₀ + 1 ≤ Dq → QueriesUpTo (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z)
      (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq)) d' := by
    intro d' hd' lay hy hX
    refine queriesPresent_allQ (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq)) (Be := B₀) ?_ (D := Dq) rfl ?_ hd' lay hy hX
    · intro x hx
      rw [Shape.eall_withME, Shape.eall_withQueries] at hx
      have h1 := wdepth_lt_nlv ((declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq)).canonS x.2.1)
      have h2 := nlv_canonS_le (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq)) x.2.1
      have h3 := eall_tok_le hT0 (by rw [Shape.eall_withQueries]; exact hx)
      omega
    · intro b hb
      rw [Shape.bmaps_withME, Shape.bmaps_withQueries] at hb
      have h1 := wdepth_lt_nlv ((declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq)).canonS b.2.2.1)
      have h2 := nlv_canonS_le (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq)) b.2.2.1
      have h3 := bmaps_tok_le hT0 (by rw [Shape.bmaps_withQueries]; exact hb)
      omega
  refine ⟨(declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq)), (declA (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs), ?_, hqs,
    fun hGs => declShape_skelCover (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs
      hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq) hlen Finset.univ.toList (lidxOf bs hbs)
      (fun l => Finset.mem_toList.2 (Finset.mem_univ l)) (fun _ _ x => mem_lidxOf bs hbs x) hGs, ?_⟩
  · exact
      { dims := rfl
        kdim := rfl
        nsym := rfl
        extra := rfl
        head := declShape_head (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq)
        lits := declShape_lits (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq) hlen
        cat := declShape_cat (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq)
        catRead := declShape_catRead (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq) hlen
        actL := fun c hc i hi => (declShape_act (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq) hlen c hc i hi).1
        actR := fun c hc i hi => (declShape_act (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq) hlen c hc i hi).2
        actSz := declShape_actSz (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq) hlen
        sym := Shape.SymShapeOK.withME hok
        bound := hbound
        queries := fun lay hy hX => hqs _ (by
          have h1 : B₀ + 3 ≤ (B₀ + 3) ^ 2 := Nat.le_self_pow (by norm_num) _
          unfold hLeaves at hDq
          omega) lay hy hX
        enc := by
          intro tl₀ ext₀ bas hk hb₀ cs q hq
          obtain ⟨Mt, ⟨X, Y, g, hX, hY, hg⟩, hev⟩ := declEnc_fixed (bimDims G R D z) (bimE G R D z)
            (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) []
            hs (allQ 2 Dq) hdl hlen bas hk tl₀ ext₀ hb₀ cs q hq
          subst hg
          exact ⟨X, Y, g, hX, hY, fun tl ext hb => hev tl ext hb⟩ }
  · intro tl ext htl hbud
    refine ⟨tyNorm_extend_le ⟨hbound, ?_, ?_⟩ rfl tl ext hbud, ?_⟩
    · intro t ht l hl
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
        exact (hhs x hx).2.2.2 l hl
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop ht)
        obtain ⟨j, hj⟩ := balSkel_lits (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] u hu l hl
        exact absurd hj (by simp)
    · exact le_of_eq (tyNorm_nil _)
    · rw [declShape_extend_fillUniv (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq) tl ext]
      obtain ⟨hbox, hact, hsym, Mo, Da, hD, hL, hT⟩ := declModel (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 Dq) 𝒮 tl ext hcups hc hx h hsg eb Lb
        heb hE hH hG hcov hlen (fun x hx => (hhs x hx).2.2.1) htl
      exact ⟨hbox, hact, hsym, Mo, Da, hD, hL, hT⟩

include hbs in
/-- **The skeleton of sharp data in the bimodule realization with declared slots** (Theorem 45.2; Sections 43 and 44):
`bim_declFactsC` without the reading of the generators of the plain calculus. -/
theorem bim_declFacts {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
    {sg₀ : List (Σ U V : Word Bool, real D U ⟶ real D V)} (hcups : sg = cupsList r s ++ sg₀)
    (hc : ConjugateCups C d D r s) (hx : s ≫ Z.hb true (D false) = r)
    (𝒮 : SymmetricSpaces D d) (h : AppendChecks 𝒮 bs (centralPassages R Z) E (listGens sg))
    (hsg : ∀ g ∈ sg, g.2.2 ∈ 𝒮.S g.1 g.2.1)
    (eb Lb : ℕ) (heb : 1 ≤ eb) (hE : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ eb)
    (hH : ∀ i U j V, wlen U + wlen V ≤ Lb → H 𝒮 bs i U j V = ⊤)
    (hG : ∀ g ∈ Gs, eb * (wlen g.1 + wlen g.2.1) ≤ Lb)
    (prm : PairInts) (bnd : SkelInts → ℕ) {B₀ : ℕ} (hW : (SKb).WithinB B₀)
    (hhs : ∀ x ∈ hs, x.Within prm.2.2.2.1 prm.2.2.2.2.2.1) (hdB : prm.2.2.2.1 ≤ B₀)
    (hbnd : B₀ + qBound 2 (hLeaves B₀) ≤ bnd prm.skel) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM), SkelFacts G R D hz prm bnd hs Gs s₀ A₀ ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ x ∈ tl, Boxed x.1 x.2.1 x.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ prm.2.2.2.2.2.2 →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ shapeNorm ⟨bnd prm.skel, prm.2.2.2.2.2.1, prm.2.2.2.2.2.2⟩ ∧
        SkelModel G R D hz (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) := by
  obtain ⟨s₀, A₀, hF, -, -, hM⟩ := bim_declFactsC G R D hz Z bs hbs E sg hs Gs hcups hc hx 𝒮 h hsg eb Lb heb hE hH hG
    prm bnd hW hhs hdB (hLeaves B₀) le_rfl hbnd
  exact ⟨s₀, A₀, hF, hM⟩

end Bim

/-! ### The bounded pair theorem -/

universe u v

/-- **The stable-length bound dominates the leaf bound**: `dG ≤ pM n p k dG`. -/
theorem le_pM (n p k dG : ℕ) : dG ≤ pM n p k dG := by
  have h0 : 0 < SymPlGH.Decision.Bounds.treeHeight (2 * (k * k + 1) * pP0 n p k * pP0 n p k)
      (fun j => sharpSeq (pGl n dG) (pRQ n p k + (j + 1))) :=
    SymPlGH.Decision.Bounds.length_lt_treeHeight _ _ ⟨fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  have h1 : 1 ≤ pA n p k dG := by unfold pA; omega
  have h2 : sharpSeq (pGl n dG) 1 ≤ pM n p k dG := sharpSeq_mono _ h1
  have h3 : sharpSeq (pGl n dG) 1 = 2 * (2 * 6 + 2 * pE n + 4 + pE n * dG + 6) := rfl
  have h4 : dG ≤ pE n * dG := Nat.le_mul_of_pos_left _ (by unfold pE; omega)
  omega

/-- **The bounded pair theorem at given sharp data** (Sections 43 and 44; Theorem 45.2): the conclusion of
`pair_shapeData_coreN` for decompositions `E` with at most `blockBound n` blocks on normal words of at most `pE n`
letters, maps `b` on canonical words of at most `m ≤ pM n p k dG` letters with at most `pNb n p k` of them for each
pair of remainders, passing the append checks of the symmetric spaces of the cups and the states at `m` with all spaces
`H` full up to length `L`, and generators `Gs` within `L`. The skeleton is built from these data, with all pairs of
words of depth at most `hLeaves (pB0 + dM)` as queries: they contain the queries of the block tests of every layout
whose words have at most `dM` letters (`QueriesUpTo`), within the bounds `pairBndT dM` and `pairNormT dM`. When `Gs`
contains the generators of the data (`sharpList`), every generator of the plain calculus of the skeleton is read by a
generator of the whole category (`SkelCover`). -/
theorem pair_shapeData_coreExt {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    {Γ : Type} [Fintype Γ] {n p k : ℕ} (hn : Fintype.card Γ ≤ n) (hk : F.k ≤ k)
    (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
    {r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true} {s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false}
    (hc : ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s)
    (hx : s ≫ Z.hb true (D false) = r)
    (R : Finset Γ × Bool → TargetRanges d)
    (fin : ∀ X Y : TargetRanges d, FiniteDimensional ℂ (X ⟶ Y))
    (hD : ∀ b, Fintype.card (G.ranges.obj (D b)).bim.ι ≤ pDl n p)
    (hR : ∀ i, Fintype.card (G.ranges.obj (rem R i)).bim.ι ≤ pRm n p k)
    (hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ k)
    (E : Decompositions (Finset Γ × Bool) Bool R D) (bs : RemainderMaps (Finset Γ × Bool) Bool R D)
    (hbs : ∀ i j, Finite (bs.idx i j)) (m L : ℕ)
    (hEn : ∀ i l, (E.blocks i l).length ≤ blockBound n)
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ pE n)
    (hEv : ∀ i l, ∀ x ∈ E.blocks i l, nlv x.2.1 ≤ pE n + 1)
    (hNb : ∀ i j, Nat.card (bs.idx i j) ≤ pNb n p k)
    (hcan : ∀ i j (x : bs.idx i j), ∃ l : List Bool, bs.word x = canonL l ∧ l.length ≤ m)
    (hA : AppendChecks (stSpaces (d := DaggerKaroubi.monoidalDagger d) fin r s m) bs (centralPassages R Z) E
      (listGens (stGens fin r s m)))
    (hsg : ∀ g ∈ stGens fin r s m, g.2.2 ∈ (stSpaces (d := DaggerKaroubi.monoidalDagger d) fin r s m).S g.1 g.2.1)
    (hH : ∀ i U j V, wlen U + wlen V ≤ L → H (stSpaces (d := DaggerKaroubi.monoidalDagger d) fin r s m) bs i U j V = ⊤)
    (dM dG cnt litN extraN : ℕ) (hm : m ≤ pM n p k dG) (hs : List DSlot)
    (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)), real (gl R D) X ⟶ real (gl R D) Y))
    (hcw : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) (hcnt : hs.length + Gs.length ≤ cnt)
    (hhs : ∀ h ∈ hs, h.Within dG litN) (hG : ∀ g ∈ Gs, pE n * (wlen g.1 + wlen g.2.1) ≤ L) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM),
      SkelFacts G.ranges R D id_zeroRangeOf (n, p, k, dG, cnt, litN, extraN) (pairBndT dM) hs Gs s₀ A₀ ∧
      QueriesUpTo s₀ dM ∧
      ((∀ g ∈ sharpList (centralPassages R Z) E bs (stGens fin r s m) [true, false] Finset.univ.toList
          (lidxOf bs hbs), g ∈ Gs) → SkelCover s₀ A₀) ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pairNormT dM (n, p, k, dG, cnt, litN, extraN) ∧
        SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) := by
  classical
  have hΓ : Fintype.card Γ ≤ n := hn
  have hsize := finrank_states_le_units G.ranges D hD hunitk
  have hcardκ : Fintype.card (Finset Γ × Bool) + 2 ≤ pNl n := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool]
    unfold pNl
    have : 2 ^ Fintype.card Γ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hΓ
    rw [pow_succ]; omega
  -- the numbers of the skeleton
  have hzc : Fintype.card (G.ranges.obj (zeroRangeOf d)).bim.ι ≤ k :=
    (card_ranges_le G (zeroRangeOf d)).trans ((card_unit_obj G).le.trans (by
      change Fintype.card (Fin F.k) ≤ k; rw [Fintype.card_fin]; exact hk))
  have hDmD : pDl n p ≤ pDm n p k := by unfold pDm; omega
  have hDmR : pRm n p k ≤ pDm n p k := by unfold pDm; omega
  have hDmk : k ≤ pDm n p k := by unfold pDm; omega
  have hdimsB : ∀ x ∈ bimDims G.ranges (R) (D) (zeroRangeOf d), x ≤ pDm n p k :=
    bimDims_le G.ranges (R) (D) (zeroRangeOf d) (fun b => (hD b).trans hDmD)
      (fun l => (hR (some l)).trans hDmR) (hzc.trans hDmk)
  have hDm := dimU_le (bimA G.ranges (R) (D) (zeroRangeOf d))
    (bim_hcard G.ranges id_zeroRangeOf) (hk.trans hDmk) hdimsB
  have hdl : (bimDims G.ranges (R) (D) (zeroRangeOf d)).length ≤ pNl n := by
    simp only [bimDims, List.length_map, List.length_range]; omega
  have hp01 : 1 ≤ pP0 n p k := le_max_left _ _
  have hsgl : (stGens fin r s m).length ≤
      pNs n p k dG := by
    have h1 := length_statesList_le fin hp01 hsize m
    have h2 : (k * k + 1) * (2 ^ (m + 1) * pP0 n p k ^ m) ≤
        (k * k + 1) * (2 ^ (pM n p k dG + 1) * pP0 n p k ^ pM n p k dG) :=
      Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hp01 hm))
    simp only [stGens, List.length_append, cupsList, List.length_cons, List.length_nil]
    unfold pNs; omega
  have hLw : pM n p k dG + pE n + dG + 4 = pLw n p k dG := rfl
  have hbsw : ∀ i j (x : bs.idx i j), nlv (bs.word x) + 1 ≤ pLw n p k dG := fun i j x => by
    obtain ⟨l, e, hl⟩ := hcan i j x
    rw [e]; have := nlv_canonL l; omega
  have hEw' : ∀ i l, ∀ x ∈ E.blocks i l, nlv x.2.1 + 1 ≤ pLw n p k dG := fun i l x hx => by
    have := hEv i l x hx; unfold pLw; omega
  have hsgw : ∀ g ∈ stGens fin r s m,
      nlv g.1 ≤ pLw n p k dG ∧ nlv g.2.1 ≤ pLw n p k dG := fun g hg => by
    have := nlv_stGens fin hg; omega
  have hcw' : ∀ g ∈ declConsts (R) (D) hs ++ Gs,
      nlv g.1 + 1 ≤ pLw n p k dG ∧ nlv g.2.1 + 1 ≤ pLw n p k dG := fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨h1, h2⟩ := nlv_declConsts (R) (D) hs g hg
      omega
    · have := hcw g hg
      rw [← nlv_eq_length_leaves, ← nlv_eq_length_leaves] at this; omega
  have hcl : (declConsts (R) (D) hs).length + Gs.length ≤ cnt := by
    rw [length_declConsts]; exact hcnt
  have hs1 : ((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) *
      (((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) * pNb n p k) ≤
      (pNl n + 1) * ((pNl n + 1) * pNb n p k) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hs2 : (bimDims G.ranges (R) (D) (zeroRangeOf d)).length *
      ((bimDims G.ranges (R) (D) (zeroRangeOf d)).length * blockBound n) ≤
      pNl n * (pNl n * blockBound n) := Nat.mul_le_mul hdl (Nat.mul_le_mul_right _ hdl)
  have hs3 : ((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) * F.k ≤
      (pNl n + 1) * k := Nat.mul_le_mul (by omega) hk
  have hW := balSkel_withinB (bimDims G.ranges (R) (D) (zeroRangeOf d))
    (bimE G.ranges (R) (D) (zeroRangeOf d))
    (bimA G.ranges (R) (D) (zeroRangeOf d)) (bim_hcard G.ranges id_zeroRangeOf)
    (bimΦ G.ranges (R) (D) (zeroRangeOf d)) (Z) bs hbs
    E (stGens fin r s m)
    (declConsts (R) (D) hs) Gs (fun _ => none) []
    (Dm := pDm n p k) (Lw := pLw n p k dG) (Nb := pNb n p k) (Ne := blockBound n) (B := pB0 n p k dG cnt)
    hDm (by unfold pDm; omega) (by omega) hNb hbsw hEn hEw' hsgw hcw'
    (by unfold pB0; omega) (by unfold pB0 pSlots; omega) (by unfold pB0; omega) (by unfold pB0; omega)
    (by unfold pB0; omega) (by unfold pB0; omega) (fun x hx => (hdimsB x hx).trans (by unfold pB0; omega))
  have hdB : dG ≤ pB0 n p k dG cnt := by unfold pB0; omega
  have hDq : hLeaves (pB0 n p k dG cnt) ≤ hLeaves (pB0 n p k dG cnt + dM) := by
    unfold hLeaves
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨s₀, A₀, hF, hQ, hC, hM⟩ := bim_declFactsC G.ranges (R) (D) id_zeroRangeOf
    (Z) bs hbs E (stGens fin r s m) hs Gs rfl hc hx
    (stSpaces (d := DaggerKaroubi.monoidalDagger d) fin r s m) hA hsg (pE n) L (by unfold pE; omega) hEl hH hG
    (n, p, k, dG, cnt, litN, extraN) (pairBndT dM) hW hhs hdB (hLeaves (pB0 n p k dG cnt + dM)) hDq le_rfl
  have hQd : dM + pB0 n p k dG cnt + 1 ≤ hLeaves (pB0 n p k dG cnt + dM) := by
    have h1 : pB0 n p k dG cnt + dM + 3 ≤ (pB0 n p k dG cnt + dM + 3) ^ 2 := Nat.le_self_pow (by norm_num) _
    unfold hLeaves
    omega
  exact ⟨s₀, A₀, hF, hQ dM hQd, hC, fun tl extra htl hb => hM tl extra htl hb⟩

/-- **The bounded pair theorem from the data of the finite tests, at an integer `n ≥ |Γ|`** (Sections 43 and 44):
the conclusion of `PairShapeDataC` at the alphabet of Lemma 43.2 — symmetric letters `D` with conjugate
exchanged cups, remainders `R` indexed by `Finset Γ × Bool` with their duals, isometric decompositions whose words
have at most `2n + 2` letters, at most `blockBound n` blocks — whose realizations have the sizes of Theorem 43.9 at
`n`. -/
theorem pair_shapeData_coreN {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    {Γ : Type} [Fintype Γ] {n p k : ℕ} (hn : Fintype.card Γ ≤ n) (hk : F.k ≤ k)
    (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
    {r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true} {s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false}
    (hc : ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s)
    (hx : s ≫ Z.hb true (D false) = r)
    (R : Finset Γ × Bool → TargetRanges d) (dR : Option (Finset Γ × Bool) → TargetRanges d)
    (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (pairW : ∀ V, ExactPairing (real D (dualD V)) (real D V))
    (E : Decompositions (Finset Γ × Bool) Bool R D) (hE : E.Isometric (DaggerKaroubi.monoidalDagger d))
    (hEw0 : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ 2 * n + 2)
    (hEn0 : ∀ i l, (E.blocks i l).length ≤ blockBound n)
    (rows : ∀ X : TargetRanges d, (DaggerKaroubi.monoidalDagger d).toComplexDagger.RowState X)
    (fin : ∀ X Y : TargetRanges d, FiniteDimensional ℂ (X ⟶ Y))
    (hD : ∀ b, Fintype.card (G.ranges.obj (D b)).bim.ι ≤ pDl n p)
    (hR : ∀ i, Fintype.card (G.ranges.obj (rem R i)).bim.ι ≤ pRm n p k)
    (hdR : ∀ i, Fintype.card (G.ranges.obj (dR i)).bim.ι ≤ pRm n p k)
    (hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ k)
    (dG cnt litN extraN : ℕ) (hs : List DSlot)
    (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)), real (gl R D) X ⟶ real (gl R D) Y))
    (hcw : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) (hcnt : hs.length + Gs.length ≤ cnt)
    (hhs : ∀ h ∈ hs, h.Within dG litN) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM),
      SkelFacts G.ranges R D id_zeroRangeOf (n, p, k, dG, cnt, litN, extraN) pairBnd hs Gs s₀ A₀ ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pairNorm (n, p, k, dG, cnt, litN, extraN) ∧
        SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) := by
  classical
  have hΓ : Fintype.card Γ ≤ n := hn
  -- the states and the jointly faithful ordinary readings
  have hsize := finrank_states_le_units G.ranges D hD hunitk
  obtain ⟨J, hJ⟩ := exists_jointRead Z rows fin hc hx (p := pP0 n p k) (finrank_states_le_pos G.ranges D hD hunitk)
  have hJk : J.a ≤ k * k + 1 := hJ.trans ((finrank_unit_le G.ranges hunitk).trans (Nat.le_succ _))
  -- the decomposition blocks
  have hEl : ∀ i l, ∀ x ∈ E.normal.blocks i l, wlen x.2.1 ≤ pE n := fun i l x hx => by
    obtain ⟨y, hy, -, e⟩ := Decompositions.wlen_normal hx
    rw [e]; have := hEw0 i l y hy; unfold pE; omega
  have hEw : ∀ i l, ∀ x ∈ E.normal.blocks i l, nlv x.2.1 + 1 ≤ pE n + 2 := fun i l x hx => by
    obtain ⟨y, hy, e, -⟩ := Decompositions.wlen_normal hx
    rw [e]; have := nlv_canonL (wlistL y.2.1); rw [length_wlistL] at this
    have := hEw0 i l y hy; unfold pE; omega
  have hEn : ∀ i l, (E.normal.blocks i l).length ≤ blockBound n := fun i l => by
    rw [Decompositions.length_normal]; exact hEn0 i l
  -- the bounded sharp data (Lemma 43.8)
  obtain ⟨a, ha, bs, hbs, hbn, hcan, hbw, hA, hsg, hH⟩ :=
    exists_boundedSharpData_card SymPlGH.Tensor.Symmetry.fixedTensorsStatement rows fin (Z) J
      (K := 2 * (k * k + 1) * pP0 n p k * pP0 n p k) (units_mul_le hJk)
      (dR) (pairR) dualD (pairW) wlen_dualD
      E.normal (Decompositions.normal_isometric hE) hEl (pGl n dG) (fun m' => by unfold pGl; omega)
  -- the bounds on the index and the length
  have hcardκ : Fintype.card (Finset Γ × Bool) + 2 ≤ pNl n := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool]
    unfold pNl
    have : 2 ^ Fintype.card Γ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hΓ
    rw [pow_succ]; omega
  have hEnd : ∀ i j, Module.finrank ℂ (dR i ⊗ rem (R) j ⟶
      dR i ⊗ rem (R) j) ≤ pNb n p k := fun i j => by
    have h1 := card_tensor_obj_le G.ranges (dR i) (rem (R) j)
    have h2 : Fintype.card (G.ranges.obj (dR i ⊗ rem (R) j)).bim.ι ≤
        pRm n p k * pRm n p k := h1.trans (Nat.mul_le_mul (hdR i) (hR j))
    refine (finrank_hom_le G.ranges _ _).trans ?_
    unfold pNb; rw [pow_two]; exact Nat.mul_le_mul h2 h2
  have hrQ : (∑ t : Option (Finset Γ × Bool) × Option (Finset Γ × Bool),
      Module.finrank ℂ (dR t.1 ⊗ rem (R) t.2 ⟶
        dR t.1 ⊗ rem (R) t.2)) ≤ pRQ n p k := by
    refine (Finset.sum_le_card_nsmul _ _ (pNb n p k) fun t _ => hEnd t.1 t.2).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_option, smul_eq_mul]
    unfold pRQ
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have ha' : a ≤ pA n p k dG := ha.trans (Nat.add_le_add hrQ (treeHeight_mono fun j =>
    sharpSeq_mono _ (by omega)))
  have hm : (sharpSeq (pGl n dG) a) ≤ pM n p k dG := sharpSeq_mono _ ha'
  have hG : ∀ g ∈ Gs, pE n * (wlen g.1 + wlen g.2.1) ≤ pGl n dG (sharpSeq (pGl n dG) a) := fun g hg => by
    have h1 := hcw g hg
    have w1 : wlen g.1 ≤ (leaves g.1).length := by
      rw [← wlen_leaves]; exact List.length_filter_le _ _
    have w2 : wlen g.2.1 ≤ (leaves g.2.1).length := by
      rw [← wlen_leaves]; exact List.length_filter_le _ _
    have := Nat.mul_le_mul_left (pE n) (show wlen g.1 + wlen g.2.1 ≤ dG by omega)
    unfold pGl; omega
  obtain ⟨s₀, A₀, hF, -, -, hM⟩ := pair_shapeData_coreExt G hn hk D Z hc hx R fin hD hR hunitk E.normal bs hbs
    (sharpSeq (pGl n dG) a) (pGl n dG (sharpSeq (pGl n dG) a)) hEn hEl (fun i l x hx => by have := hEw i l x hx; omega)
    (fun i j => (hbn i j).trans (hEnd i j)) hcan hA hsg hH 0 dG cnt litN extraN hm hs Gs hcw hcnt hhs hG
  exact ⟨s₀, A₀, hF, hM⟩

/-- **The bounded pair theorem from the data of the finite tests** (for Theorem 43.9): the
conclusion of `PairShapeDataC` at the alphabet of Lemma 43.2 — symmetric letters `D` with conjugate exchanged cups,
remainders `R` indexed by `Finset Γ × Bool` with their duals, isometric decompositions whose words have at most
`2|Γ| + 2` letters, at most `blockBound |Γ|` blocks — whose realizations have the sizes of Theorem 43.9:
`pair_shapeData_coreN`, the words and blocks bounded at `|Γ| ≤ n`. -/
theorem pair_shapeData_core {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    {Γ : Type} [Fintype Γ] {n p k : ℕ} (hn : Fintype.card Γ ≤ n) (hk : F.k ≤ k)
    (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
    {r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true} {s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false}
    (hc : ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s)
    (hx : s ≫ Z.hb true (D false) = r)
    (R : Finset Γ × Bool → TargetRanges d) (dR : Option (Finset Γ × Bool) → TargetRanges d)
    (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (pairW : ∀ V, ExactPairing (real D (dualD V)) (real D V))
    (E : Decompositions (Finset Γ × Bool) Bool R D) (hE : E.Isometric (DaggerKaroubi.monoidalDagger d))
    (hEw0 : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ 2 * Fintype.card Γ + 2)
    (hEn0 : ∀ i l, (E.blocks i l).length ≤ blockBound (Fintype.card Γ))
    (rows : ∀ X : TargetRanges d, (DaggerKaroubi.monoidalDagger d).toComplexDagger.RowState X)
    (fin : ∀ X Y : TargetRanges d, FiniteDimensional ℂ (X ⟶ Y))
    (hD : ∀ b, Fintype.card (G.ranges.obj (D b)).bim.ι ≤ pDl n p)
    (hR : ∀ i, Fintype.card (G.ranges.obj (rem R i)).bim.ι ≤ pRm n p k)
    (hdR : ∀ i, Fintype.card (G.ranges.obj (dR i)).bim.ι ≤ pRm n p k)
    (hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ k)
    (dG cnt litN extraN : ℕ) (hs : List DSlot)
    (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)), real (gl R D) X ⟶ real (gl R D) Y))
    (hcw : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) (hcnt : hs.length + Gs.length ≤ cnt)
    (hhs : ∀ h ∈ hs, h.Within dG litN) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM),
      SkelFacts G.ranges R D id_zeroRangeOf (n, p, k, dG, cnt, litN, extraN) pairBnd hs Gs s₀ A₀ ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pairNorm (n, p, k, dG, cnt, litN, extraN) ∧
        SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) :=
  pair_shapeData_coreN G hn hk D Z hc hx R dR pairR pairW E hE (fun i l x hx => (hEw0 i l x hx).trans (by omega))
    (fun i l => (hEn0 i l).trans (blockBound_mono hn)) rows fin hD hR hdR hunitk dG cnt litN extraN hs Gs hcw hcnt hhs

/-- **The bounded pair theorem on skeletons** (for Theorem 43.9):
`PairShapeDataC` with the size bound `pairNorm` and the index bound `pairBnd`. -/
theorem pair_shapeDataC : PairShapeDataC.{u, v} pairNorm pairBnd := by
  intro C _ _ _ _ _ _ d K _ _ _ F G Λ Zl U Γ _ _ lt sums Pc hPD selfDual n p k hn hk hkp hp hz
  classical
  obtain ⟨E0, hE0, hE0w, hE0n⟩ := U.exists_decompositionsL lt sums Pc hPD
  refine ⟨U.letter lt sums, Finset Γ × Bool, inferInstance, U.remObj lt sums Pc, fun q => ⟨({q}, false),
      (λ_ _).inv ≫ _ ◁ ((ρ_ _).inv ≫
        eqToHom (congrArg (listObj (fun p => incl d (Pc p))) (Finset.sort_singleton _ q).symm)),
      LetterPassages.isUnitary_comp (LetterPassages.isUnitary_leftUnitor_inv _)
        (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_comp
          (LetterPassages.isUnitary_rightUnitor_inv _) (isUnitary_eqToHom _)))⟩, ?_⟩
  intro dG cnt litN extraN hs Gs hcw hcnt hhs
  -- sizes (Theorem 43.9)
  have hΓ : Fintype.card Γ ≤ n := hn
  have hcZ : ∀ a, Fintype.card (G.obj (Zl a)).bim.ι ≤ p * p + 1 := fun a => (hz a).trans (by omega)
  have hpP : ∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p + 1 := fun q => (hp q).trans (by omega)
  have hD : ∀ b, Fintype.card (G.ranges.obj ((U.letter lt sums) b)).bim.ι ≤ pDl n p := by
    have hm : (Fintype.card Γ + Fintype.card Γ * Fintype.card Γ) * ((p * p + 1) * (p * p + 1)) ≤ pDl n p :=
      Nat.mul_le_mul_right _ (Nat.add_le_add hΓ (Nat.mul_le_mul hΓ hΓ))
    intro b; cases b
    · exact (card_letter_false_le G U lt sums (by omega) hcZ).trans hm
    · exact (card_letter_true_le G U lt sums (by omega) hcZ).trans hm
  have hRmono : max k (Fintype.card Γ * (p * p + 1)) * ((p + 1) ^ Fintype.card Γ * k) ≤ pRm n p k :=
    Nat.mul_le_mul (max_le_max le_rfl (Nat.mul_le_mul_right _ hΓ))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hΓ))
  have hR : ∀ i, Fintype.card (G.ranges.obj (rem (U.remObj lt sums Pc) i)).bim.ι ≤ pRm n p k := fun i =>
    (card_rem_le G U lt sums Pc hcZ hpP (by omega) hk i).trans hRmono
  have hdR : ∀ i, Fintype.card (G.ranges.obj (U.dualRem lt sums Pc selfDual i)).bim.ι ≤ pRm n p k := fun i =>
    (card_dualRem_le G U lt sums Pc selfDual hcZ hpP (by omega) hk i).trans hRmono
  have hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ k := (card_unit_ranges G).le.trans hk
  exact pair_shapeData_core G hn hk (U.letter lt sums) (U.pairLetters lt sums) (U.letter_conjugateCups lt sums)
    (U.letter_exchanged lt sums) (U.remObj lt sums Pc) (U.dualRem lt sums Pc selfDual)
    (U.pairRem lt sums Pc selfDual) (U.pairD lt sums) E0 hE0 hE0w hE0n
    (fun X => rangeRowState X (U.rows X.obj.X)) (range_finiteDimensional d.toComplexDagger U.fin)
    hD hR hdR hunitk dG cnt litN extraN hs Gs hcw hcnt hhs

end SymPlGH.Decision.Bounded
