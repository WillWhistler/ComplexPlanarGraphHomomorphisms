module

public import SymPlGH.Paper.OddMomentShapesWords
public import SymPlGH.Paper.Section44HomUnit
public import SymPlGH.Paper.Section44WithinVB1Skel

/-!
# The skeleton of a shape with the counts of its comparisons and further tensors (Theorem 44.4, Step 5)

As `bim_declFacts_words`, the skeleton of sharp data in the bimodule realization, with two more counts:
every row of comparisons of the skeleton has as many entries as the comparison has blocks
(`cmpRowsLen_declShape`), and the symmetric generators of the skeleton are those of the sharp data
(`length_symGens_declShape`). The further tensors of the sharp data on strings of at most `m`
exchangeable wires number at most `dim 𝒩 · Σ_{j ≤ m} (2e)^j` for exchangeable letters of dimension at
most `e` (`length_statesList_le_pow`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded SymPlGH.Decision.Spaces.Graded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

section Rows

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))
  (hs : List DSlot) (qs : List (List ℕ × List ℕ × List (List ℕ)))

/-- **The rows of comparisons of the skeleton have as many entries as the comparisons have blocks.** -/
theorem cmpRowsLen_declShape {N : ℕ} (hE : ∀ i l, (E.blocks i l).length ≤ N) :
    ∀ Rw ∈ (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).eblocks, ∀ row ∈ Rw,
      row.length ≤ N := by
  intro Rw hR row hrow
  change Rw ∈ (numLLL _ (balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).eb).map
    (List.map (List.map fun x => (x.1.1, x.1.2.1, x.2))) at hR
  obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hR
  obtain ⟨row', hrow', rfl⟩ := List.mem_map.1 hrow
  obtain ⟨R₀, hR₀, hrow₀⟩ := mem_numLLL_row hR' hrow'
  dsimp only [balSkel] at hR₀
  obtain ⟨cc, -, rfl⟩ := List.mem_map.1 hR₀
  obtain ⟨l, -, hl⟩ := List.mem_map.1 hrow₀
  rw [List.length_map]
  have h := congrArg List.length hl
  simp only [List.length_map] at h
  rw [← h]
  simp only [Decompositions.mapR, List.length_map]
  exact hE _ _

/-- **The symmetric generators of the skeleton are those of the sharp data.** -/
theorem length_symGens_declShape :
    (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).symGens.length = sg.length := by
  change ((numFrom _ (balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).sy).map _).length = _
  rw [List.length_map, length_numFrom]
  dsimp only [balSkel]
  rw [List.length_map]

end Rows

section BimWords

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (hs : List DSlot) (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))

local notation "SKb" => balSkel (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz)
  (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) []

include hbs in
/-- **The skeleton of sharp data in the bimodule realization, with its counts and its strings**:
`bim_declFacts` with the number of listed maps of the skeleton and, for decompositions whose comparisons end at
two remainders with words of at most `c` letters, the same count on the rows of blocks of the skeleton; the strings of the listed maps are the words of the maps
`b` of the sharp data and those of the symmetric generators are the words of `sg`; when these words and those of the
blocks are canonical, its tables are those of (VB1) (`SkelTables`); when `Gs` is the list of the generators of the sharp data, its
generators of the whole category are those of its plain calculus (`CatSharp`); its queries are all pairs of words of depth at most `hLeaves B₀` and contain those of
the layouts of words of at most `dM` letters when `dM + B₀ + 1 ≤ hLeaves B₀` (`QueriesUpTo`), and when `Gs` contains
the generators of the sharp data every generator of its plain calculus is read by a generator of the whole category
(`SkelCover`). -/
theorem bim_declFacts_rows {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
    {sg₀ : List (Σ U V : Word Bool, real D U ⟶ real D V)} (hcups : sg = cupsList r s ++ sg₀)
    (hc : ConjugateCups C d D r s) (hx : s ≫ Z.hb true (D false) = r)
    (𝒮 : SymmetricSpaces D d) (h : AppendChecks 𝒮 bs (centralPassages R Z) E (listGens sg))
    (hsg : ∀ g ∈ sg, g.2.2 ∈ 𝒮.S g.1 g.2.1)
    (eb Lb : ℕ) (heb : 1 ≤ eb) (hE : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ eb)
    (hH : ∀ i U j V, wlen U + wlen V ≤ Lb → H 𝒮 bs i U j V = ⊤)
    (hG : ∀ g ∈ Gs, eb * (wlen g.1 + wlen g.2.1) ≤ Lb)
    (prm : PairInts) (bnd : SkelInts → ℕ) {B₀ : ℕ} (hW : (SKb).WithinB B₀)
    (hhs : ∀ x ∈ hs, x.Within prm.2.2.2.1 prm.2.2.2.2.2.1) (hdB : prm.2.2.2.1 ≤ B₀)
    (hbnd : B₀ + qBound 2 (hLeaves B₀) ≤ bnd prm.skel) (c : ℕ) (hEc : CmpCount E c) (N : ℕ)
    (hEN : ∀ i l, (E.blocks i l).length ≤ N)
    (hsgc : ∀ g ∈ sg, (∃ l, g.1 = canonL l) ∧ ∃ l, g.2.1 = canonL l)
    (hbwc : ∀ i j (x : bs.idx i j), ∃ l, bs.word x = canonL l)
    (hEwc : ∀ i l, ∀ x ∈ E.blocks i l, ∃ l', x.2.1 = canonL l') :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM), SkelFacts G R D hz prm bnd hs Gs s₀ A₀ ∧
      SymPlGH.Paper.PrintedRows.SkelTables s₀ ∧
      (Gs = sharpList (centralPassages R Z) E bs sg [true, false] Finset.univ.toList (lidxOf bs hbs) →
        SymPlGH.Paper.PrintedRows.CatSharp s₀) ∧ s₀.queries = allQ 2 (hLeaves B₀) ∧ (∀ dM, dM + B₀ + 1 ≤ hLeaves B₀ → QueriesUpTo s₀ dM) ∧
      ((∀ g ∈ sharpList (centralPassages R Z) E bs sg [true, false] Finset.univ.toList (lidxOf bs hbs), g ∈ Gs) →
        SkelCover s₀ A₀) ∧
      (∀ Rw ∈ s₀.eblocks, ∀ row ∈ Rw, row.length ≤ N) ∧ s₀.symGens.length = sg.length ∧
      s₀.bmaps.length = ∑ t : Option κ × Option κ, Nat.card (bs.idx t.1 t.2) ∧
      CmpRows s₀ c ∧
      (∀ b ∈ s₀.bmaps, ∃ (i j : Option κ) (x : bs.idx i j), tokLen b.2.2.1 = wlen (bs.word x)) ∧
      (∀ g ∈ s₀.symGens, ∃ h ∈ sg, tokLen g.1 = wlen h.1 ∧ tokLen g.2.1 = wlen h.2.1) ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ x ∈ tl, Boxed x.1 x.2.1 x.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ prm.2.2.2.2.2.2 →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ shapeNorm ⟨bnd prm.skel, prm.2.2.2.2.2.1, prm.2.2.2.2.2.2⟩ ∧
        SkelModel G R D hz (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) := by
  have hlen := length_declConsts R D hs
  have hdl : 2 ≤ (bimDims G R D z).length := by simp [bimDims]
  have hT0 : tyMax Prog.shapeT (Shape.strip ((SKb).shape.withQueries [])) ≤ B₀ :=
    Skel.tyMax_strip_le hW (by simp [tyMax])
  have hcov := Model.covers_allQ (balDt_matches (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) []) hT0 le_rfl
  have hok := (balShape_symChecks_cups (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hcups hc hx (allQ 2 (hLeaves B₀))).1
  -- the index bound
  have hbound : tyMax Prog.shapeT (Shape.strip (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀)))) ≤ bnd prm.skel := by
    refine (tyMax_strip_withME _ _ _ (Skel.tyMax_strip_le (hW.mono (Nat.le_add_right B₀ (qBound 2 (hLeaves B₀))))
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
  have hqs : ∀ d', d' + B₀ + 1 ≤ hLeaves B₀ → QueriesUpTo (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))) d' := by
    intro d' hd' lay hy hX
    refine queriesPresent_allQ (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))) (Be := B₀) ?_ (D := hLeaves B₀) rfl ?_ hd' lay hy hX
    · intro x hx
      rw [Shape.eall_withME, Shape.eall_withQueries] at hx
      have h1 := wdepth_lt_nlv ((declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))).canonS x.2.1)
      have h2 := nlv_canonS_le (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))) x.2.1
      have h3 := eall_tok_le hT0 (by rw [Shape.eall_withQueries]; exact hx)
      omega
    · intro b hb
      rw [Shape.bmaps_withME, Shape.bmaps_withQueries] at hb
      have h1 := wdepth_lt_nlv ((declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))).canonS b.2.2.1)
      have h2 := nlv_canonS_le (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))) b.2.2.1
      have h3 := bmaps_tok_le hT0 (by rw [Shape.bmaps_withQueries]; exact hb)
      omega
  refine ⟨(declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))), (declA (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs), ?_,
    SymPlGH.Paper.PrintedRows.skelTables_declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz)
      (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀)) hlen hsgc hbwc
      hEwc,
    fun hGs => SymPlGH.Paper.PrintedRows.catSharp_declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z)
      (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))
      hGs, rfl, hqs,
    fun hGs => declShape_skelCover (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs
      hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀)) hlen Finset.univ.toList (lidxOf bs hbs)
      (fun l => Finset.mem_toList.2 (Finset.mem_univ l)) (fun _ _ x => mem_lidxOf bs hbs x) hGs, (cmpRowsLen_declShape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEN),
    (length_symGens_declShape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _), (length_bmaps_declShape ..),
    (cmpRows_declShape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEc),
    declShape_bmaps_wlen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    declShape_symGens_wlen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, ?_⟩
  · exact
      { dims := rfl
        kdim := rfl
        nsym := rfl
        extra := rfl
        head := declShape_head (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))
        lits := declShape_lits (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀)) hlen
        cat := declShape_cat (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))
        catRead := declShape_catRead (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀)) hlen
        actL := fun c hc i hi => (declShape_act (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀)) hlen c hc i hi).1
        actR := fun c hc i hi => (declShape_act (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀)) hlen c hc i hi).2
        actSz := declShape_actSz (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀)) hlen
        sym := Shape.SymShapeOK.withME hok
        bound := hbound
        queries := by
          intro lay hy hX
          refine queriesPresent_allQ (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))) (Be := B₀) ?_ (D := hLeaves B₀) rfl ?_ ?_ lay hy hX
          · intro x hx
            rw [Shape.eall_withME, Shape.eall_withQueries] at hx
            have h1 := wdepth_lt_nlv ((declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))).canonS x.2.1)
            have h2 := nlv_canonS_le (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))) x.2.1
            have h3 := eall_tok_le hT0 (by rw [Shape.eall_withQueries]; exact hx)
            omega
          · intro b hb
            rw [Shape.bmaps_withME, Shape.bmaps_withQueries] at hb
            have h1 := wdepth_lt_nlv ((declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))).canonS b.2.2.1)
            have h2 := nlv_canonS_le (declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))) b.2.2.1
            have h3 := bmaps_tok_le hT0 (by rw [Shape.bmaps_withQueries]; exact hb)
            omega
          · have h1 : B₀ + 3 ≤ (B₀ + 3) ^ 2 := Nat.le_self_pow (by norm_num) _
            unfold hLeaves
            omega
        enc := by
          intro tl₀ ext₀ bas hk hb₀ cs q hq
          obtain ⟨Mt, ⟨X, Y, g, hX, hY, hg⟩, hev⟩ := declEnc_fixed (bimDims G R D z) (bimE G R D z)
            (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) []
            hs (allQ 2 (hLeaves B₀)) hdl hlen bas hk tl₀ ext₀ hb₀ cs q hq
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
    · rw [declShape_extend_fillUniv (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀)) tl ext]
      obtain ⟨hbox, hact, hsym, Mo, Da, hD, hL, hT⟩ := declModel (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀)) 𝒮 tl ext hcups hc hx h hsg eb Lb
        heb hE hH hG hcov hlen (fun x hx => (hhs x hx).2.2.1) htl
      exact ⟨hbox, hact, hsym, Mo, Da, hD, hL, hT⟩

end BimWords

/-! ### The further tensors -/

section States

universe u v

theorem sum_map_flatMap_bool (g : List Bool → ℕ) :
    ∀ L : List (List Bool), ((L.flatMap fun l => [false :: l, true :: l]).map g).sum =
      (L.map fun l => g (false :: l) + g (true :: l)).sum
  | [] => rfl
  | l :: L => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, sum_map_flatMap_bool g L]
    omega

theorem sum_boolLists_le : ∀ (m : ℕ) (B : ℕ → ℕ) (g : List Bool → ℕ), (∀ l, g l ≤ B l.length) →
    ((boolLists m).map g).sum ≤ ∑ j ∈ Finset.range (m + 1), 2 ^ j * B j
  | 0, B, g, hg => by simpa [boolLists] using hg []
  | m + 1, B, g, hg => by
    have ih := sum_boolLists_le m (fun j => 2 * B (j + 1)) (fun l => g (false :: l) + g (true :: l))
      (fun l => by have h1 := hg (false :: l); have h2 := hg (true :: l); simp only [List.length_cons] at h1 h2; omega)
    have h0 := hg []
    simp only [List.length_nil] at h0
    simp only [boolLists, List.map_cons, List.sum_cons, sum_map_flatMap_bool]
    rw [Finset.sum_range_succ']
    have e : ∑ j ∈ Finset.range (m + 1), 2 ^ j * (2 * B (j + 1)) =
        ∑ j ∈ Finset.range (m + 1), 2 ^ (j + 1) * B (j + 1) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [e] at ih
    simp only [pow_zero, one_mul]
    omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {D : Bool → C} (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

/-- **The further tensors on strings of at most `m` exchangeable wires** number at most
`dim 𝒩 · Σ_{j ≤ m} (2e)^j` for exchangeable letters of dimension at most `e`. -/
theorem length_statesList_le_pow (hk0 : 0 < F.k) {e : ℕ} (he : ∀ b, Fintype.card (G.obj (D b)).bim.ι ≤ e) (m : ℕ) :
    (statesList (D := D) fin m).length ≤ F.k * ∑ j ∈ Finset.range (m + 1), (2 * e) ^ j := by
  simp only [statesList, List.length_flatMap, List.length_ofFn]
  refine (sum_boolLists_le m (fun j => F.k * e ^ j) _ (fun l => ?_)).trans (le_of_eq ?_)
  · rcases l with _ | ⟨b, l⟩
    · simp only [List.length_nil, pow_zero, mul_one]
      exact SymPlGH.Paper.PrintedRows.finrank_end_unit_le G
    · have hw : 0 < wlen (canonL (b :: l)) := by rw [wlen_canonL]; simp
      refine (SymPlGH.Paper.PrintedRows.finrank_states_le_card G D _ hw).trans ?_
      rw [wlen_canonL]
      calc max (Fintype.card (G.obj (D false)).bim.ι) (Fintype.card (G.obj (D true)).bim.ι) ^ (b :: l).length
          ≤ e ^ (b :: l).length := Nat.pow_le_pow_left (max_le (he false) (he true)) _
        _ ≤ F.k * e ^ (b :: l).length := Nat.le_mul_of_pos_left _ hk0
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]; ring

end States

end SymPlGH.Paper.OddMomentSharp
