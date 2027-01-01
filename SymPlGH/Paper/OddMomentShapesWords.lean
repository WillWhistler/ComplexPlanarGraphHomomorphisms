module

public import SymPlGH.Paper.OddMomentSharp.E.CmpCore

/-!
# The strings of the listed maps and of the further tensors of a bounded shape

In the skeleton of a bounded shape in the bimodule realization (`declShape`) the listed maps `b : R_i B → R_j`
carry the words `B` of the maps of the sharp data, and the symmetric generators (the cups and the further
tensors) carry the words of the generators `sg`, both encoded by `encW`. Hence the length of the string of a
listed map is the length of the word of a map of the sharp data, and the lengths of the strings of a symmetric
generator are those of a generator in `sg` (`declShape_bmaps_wlen`, `declShape_symGens_wlen`).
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
open SymPlGH.Decision.Run SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- The number of letters of the word encoded by a token list of a shape. -/
def tokLen (l : List ℕ) : ℕ := wlen (decW l)

theorem tokLen_encW_wmap {L : Type} (σ : L → ℕ) (W : Word L) : tokLen (encW (wmap σ W)) = wlen W := by
  rw [tokLen, decW_encW, wlen_wmap]

theorem mem_numFrom_fst {α : Type} : ∀ {n : ℕ} {l : List α} {x : α × ℕ}, x ∈ numFrom n l → x.1 ∈ l
  | _, [], _, h => by simp [numFrom] at h
  | n, a :: l, x, h => by
    simp only [numFrom, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_numFrom_fst h)

section Words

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

/-- **The string of each listed map of the skeleton is the word of a map of the sharp data.** -/
theorem declShape_bmaps_wlen :
    ∀ b ∈ (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).bmaps,
      ∃ (i j : Option κ) (x : bs.idx i j), tokLen b.2.2.1 = wlen (bs.word x) := by
  intro b hb
  change b ∈ (numFrom _ (balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).bm).map _ at hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  have ha1 := mem_numFrom_fst ha
  dsimp only [balSkel] at ha1
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 ha1
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hi
  obtain ⟨x, -, hx⟩ := List.mem_map.1 hj
  refine ⟨i, j, x, ?_⟩
  rw [← hx]
  exact tokLen_encW_wmap _ _

/-- **The strings of each symmetric generator of the skeleton are those of a generator in `sg`.** -/
theorem declShape_symGens_wlen :
    ∀ g ∈ (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).symGens,
      ∃ h ∈ sg, tokLen g.1 = wlen h.1 ∧ tokLen g.2.1 = wlen h.2.1 := by
  intro g hg
  change g ∈ (numFrom _ (balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).sy).map _ at hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
  have ha1 := mem_numFrom_fst ha
  dsimp only [balSkel] at ha1
  obtain ⟨h, hh, hx⟩ := List.mem_map.1 ha1
  refine ⟨h, hh, ?_, ?_⟩
  · rw [← hx]; exact tokLen_encW_wmap _ _
  · rw [← hx]; exact tokLen_encW_wmap _ _

end Words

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
`b` of the sharp data and those of the symmetric generators are the words of `sg`. -/
theorem bim_declFacts_words {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
    {sg₀ : List (Σ U V : Word Bool, real D U ⟶ real D V)} (hcups : sg = cupsList r s ++ sg₀)
    (hc : ConjugateCups C d D r s) (hx : s ≫ Z.hb true (D false) = r)
    (𝒮 : SymmetricSpaces D d) (h : AppendChecks 𝒮 bs (centralPassages R Z) E (listGens sg))
    (hsg : ∀ g ∈ sg, g.2.2 ∈ 𝒮.S g.1 g.2.1)
    (eb Lb : ℕ) (heb : 1 ≤ eb) (hE : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ eb)
    (hH : ∀ i U j V, wlen U + wlen V ≤ Lb → H 𝒮 bs i U j V = ⊤)
    (hG : ∀ g ∈ Gs, eb * (wlen g.1 + wlen g.2.1) ≤ Lb)
    (prm : PairInts) (bnd : SkelInts → ℕ) {B₀ : ℕ} (hW : (SKb).WithinB B₀)
    (hhs : ∀ x ∈ hs, x.Within prm.2.2.2.1 prm.2.2.2.2.2.1) (hdB : prm.2.2.2.1 ≤ B₀)
    (hbnd : B₀ + qBound 2 (hLeaves B₀) ≤ bnd prm.skel) (c : ℕ) (hEc : CmpCount E c) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM), SkelFacts G R D hz prm bnd hs Gs s₀ A₀ ∧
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
  refine ⟨(declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))), (declA (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs), ?_, (length_bmaps_declShape ..),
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

section CoreWords

universe u v

open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)

/-- The strings of the cups and of the states of length at most `m` have at most `max 2 m` letters. -/
theorem wlen_stGens_le {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : Bool → C}
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) {r : 𝟙_ C ⟶ D false ⊗ D true}
    {s : 𝟙_ C ⟶ D true ⊗ D false} {m : ℕ} {g : Σ U V : Word Bool, real D U ⟶ real D V}
    (hg : g ∈ stGens fin r s m) : wlen g.1 ≤ max 2 m ∧ wlen g.2.1 ≤ max 2 m := by
  rcases List.mem_append.1 hg with hg | hg
  · simp only [cupsList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [wlen]
  · simp only [statesList, List.mem_flatMap, List.mem_ofFn] at hg
    obtain ⟨l, hl, i, rfl⟩ := hg
    refine ⟨by simp [wlen], ?_⟩
    rw [wlen_canonL]
    exact (length_le_of_mem_boolLists m hl).trans (le_max_right _ _)

/-- **The bounded pair theorem with its counts and the lengths of its strings**:
`pair_shapeData_coreCount`, and for decompositions whose comparisons end at two remainders with words of at most
`c` letters, the rows of blocks of the skeleton have the same count (`CmpRows`); the strings of the listed maps and of the
symmetric generators have at most `dM n dG A` letters. -/
theorem pair_shapeData_words {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    {κ : Type} [Fintype κ] {n a z k : ℕ} (hκ : Fintype.card κ + 2 ≤ pNl n) (hk : F.k ≤ k)
    (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
    {r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true} {s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false}
    (hc : ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s)
    (hx : s ≫ Z.hb true (D false) = r)
    (R : κ → TargetRanges d) (dR : Option (κ) → TargetRanges d)
    (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (pairW : ∀ V, ExactPairing (real D (dualD V)) (real D V))
    (E : Decompositions (κ) Bool R D) (hE : E.Isometric (DaggerKaroubi.monoidalDagger d))
    (hEw0 : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ cmpLen n)
    (hEn0 : ∀ i l, (E.blocks i l).length ≤ blockBound n)
    (c : ℕ) (hEc : CmpCount E c)
    (rows : ∀ X : TargetRanges d, (DaggerKaroubi.monoidalDagger d).toComplexDagger.RowState X)
    (fin : ∀ X Y : TargetRanges d, FiniteDimensional ℂ (X ⟶ Y))
    (hD : ∀ b, Fintype.card (G.ranges.obj (D b)).bim.ι ≤ dDl n z)
    (hR : ∀ i, Fintype.card (G.ranges.obj (rem R i)).bim.ι ≤ dRm n a z k)
    (hdR : ∀ i, Fintype.card (G.ranges.obj (dR i)).bim.ι ≤ dRm n a z k)
    (hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ k)
    (dG cnt litN extraN : ℕ) (hs : List DSlot)
    (Gs : List (Σ X Y : Word (Bool ⊕ (κ)), real (gl R D) X ⟶ real (gl R D) Y))
    (hcw : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) (hcnt : hs.length + Gs.length ≤ cnt)
    (hhs : ∀ h ∈ hs, h.Within dG litN) (A : ℕ)
    (hst : ∃ ia ≤ A, StableIndexAt (DaggerKaroubi.monoidalDagger d) fin dR R r s (dGl n dG) ia) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM),
      SkelFacts G.ranges R D id_zeroRangeOf (DimsInts.pair (n, a, z, k, dG, cnt, litN, extraN))
        (fun _ => pairBndDimsAt A (n, a, z, k, dG, cnt, litN, extraN)) hs Gs s₀ A₀ ∧
      CmpRows s₀ c ∧
      (∃ m ≤ dM n dG A, s₀.bmaps.length ≤ ∑ t : Option κ × Option κ,
        (EndMatRep.ofBimFunctor G.ranges (dR t.1 ⊗ rem R t.2)).rangeDim
          (throughSpan (real D) (fun w => wlen w ≤ m) (dR t.1 ⊗ rem R t.2))) ∧
      s₀.bmaps.length ≤ ∑ t : Option κ × Option κ, Fintype.card (G.ranges.obj (dR t.1 ⊗ rem R t.2)).bim.ι ∧
      (∀ b ∈ s₀.bmaps, tokLen b.2.2.1 ≤ dM n dG A) ∧
      (∀ g ∈ s₀.symGens, tokLen g.1 ≤ dM n dG A ∧ tokLen g.2.1 ≤ dM n dG A) ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pairNormDimsAt A (n, a, z, k, dG, cnt, litN, extraN) ∧
        SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) := by
  classical
  have hsize := finrank_states_le_units G.ranges D hD hunitk
  -- the decomposition blocks
  have hEl : ∀ i l, ∀ x ∈ E.normal.blocks i l, wlen x.2.1 ≤ cmpLen n := fun i l x hx => by
    obtain ⟨y, hy, -, e⟩ := Decompositions.wlen_normal hx
    rw [e]; exact hEw0 i l y hy
  have hEw : ∀ i l, ∀ x ∈ E.normal.blocks i l, nlv x.2.1 + 1 ≤ cmpLen n + 2 := fun i l x hx => by
    obtain ⟨y, hy, e, -⟩ := Decompositions.wlen_normal hx
    rw [e]; have := nlv_canonL (wlistL y.2.1); rw [length_wlistL] at this
    have := hEw0 i l y hy; omega
  have hEn : ∀ i l, (E.normal.blocks i l).length ≤ blockBound n := fun i l => by
    rw [Decompositions.length_normal]; exact hEn0 i l
  -- the bounded sharp data at the stable index (Lemma 43.8)
  obtain ⟨ia, ha, hsti⟩ := hst
  obtain ⟨bs, hbs, hbn, hcan, hbw, hA, hsg, hH⟩ :=
    exists_boundedSharpData_of_stable_range rows fin Z dR pairR dualD pairW wlen_dualD
      (fun i j => EndMatRep.ofBimFunctor G.ranges (dR i ⊗ rem R j))
      (fun i j => EndMatRep.ofBimFunctor_id G.ranges (dR i ⊗ rem R j)) E.normal
      (Decompositions.normal_isometric hE) hEl (dGl n dG) (fun m' => by unfold dGl; omega) hsti
  have hcardT : ∀ i j, Fintype.card (G.ranges.obj (dR i ⊗ rem R j)).bim.ι ≤ dRm n a z k * dRm n a z k :=
    fun i j => (card_tensor_obj_le G.ranges _ _).trans (Nat.mul_le_mul (hdR i) (hR j))
  have hm : sharpSeq (dGl n dG) ia ≤ dM n dG A := sharpSeq_mono _ ha
  -- the numbers of the skeleton
  have hzc : Fintype.card (G.ranges.obj (zeroRangeOf d)).bim.ι ≤ k :=
    (card_ranges_le G (zeroRangeOf d)).trans ((card_unit_obj G).le.trans (by
      change Fintype.card (Fin F.k) ≤ k; rw [Fintype.card_fin]; exact hk))
  have hDmD : dDl n z ≤ dDm n a z k := by unfold dDm; omega
  have hDmR : dRm n a z k ≤ dDm n a z k := by unfold dDm; omega
  have hDmk : k ≤ dDm n a z k := by unfold dDm; omega
  have hdimsB : ∀ x ∈ bimDims G.ranges (R) (D) (zeroRangeOf d), x ≤ dDm n a z k :=
    bimDims_le G.ranges (R) (D) (zeroRangeOf d) (fun b => (hD b).trans hDmD)
      (fun l => (hR (some l)).trans hDmR) (hzc.trans hDmk)
  have hDm := dimU_le (bimA G.ranges (R) (D) (zeroRangeOf d))
    (bim_hcard G.ranges id_zeroRangeOf) (hk.trans hDmk) hdimsB
  have hcardκ : Fintype.card κ + 2 ≤ pNl n := hκ
  have hdl : (bimDims G.ranges (R) (D) (zeroRangeOf d)).length ≤ pNl n := by
    simp only [bimDims, List.length_map, List.length_range]; omega
  have hp01 : 1 ≤ dP0 n z k := le_max_left _ _
  have hsgl : (stGens fin r s (sharpSeq (dGl n dG) ia)).length ≤ dNs n z k dG A := by
    have h1 := length_statesList_le fin hp01 hsize (sharpSeq (dGl n dG) ia)
    have h2 : (k * k + 1) * (2 ^ ((sharpSeq (dGl n dG) ia) + 1) * dP0 n z k ^ (sharpSeq (dGl n dG) ia)) ≤
        (k * k + 1) * (2 ^ (dM n dG A + 1) * dP0 n z k ^ dM n dG A) :=
      Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hp01 hm))
    simp only [stGens, List.length_append, cupsList, List.length_cons, List.length_nil]
    unfold dNs; omega
  have hNb : ∀ i j, Nat.card (bs.idx i j) ≤ dNb n a z k := fun i j =>
    (hbn i j).trans (((EndMatRep.ofBimFunctor G.ranges _).rangeDim_le_card _).trans
      ((hcardT i j).trans (by unfold dNb; exact Nat.le_self_pow (by norm_num) _)))
  have hLw : dM n dG A + cmpLen n + dG + 4 = dLw n dG A := rfl
  have hbsw : ∀ i j (x : bs.idx i j), nlv (bs.word x) + 1 ≤ dLw n dG A := fun i j x => by
    obtain ⟨l, e, hl⟩ := hcan i j x
    rw [e]; have := nlv_canonL l; omega
  have hEw' : ∀ i l, ∀ x ∈ E.normal.blocks i l, nlv x.2.1 + 1 ≤ dLw n dG A := fun i l x hx => by
    have := hEw i l x hx; omega
  have hsgw : ∀ g ∈ stGens fin r s (sharpSeq (dGl n dG) ia),
      nlv g.1 ≤ dLw n dG A ∧ nlv g.2.1 ≤ dLw n dG A := fun g hg => by
    have := nlv_stGens fin hg; omega
  have hcw' : ∀ g ∈ declConsts (R) (D) hs ++ Gs,
      nlv g.1 + 1 ≤ dLw n dG A ∧ nlv g.2.1 + 1 ≤ dLw n dG A := fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨h1, h2⟩ := nlv_declConsts (R) (D) hs g hg
      omega
    · have := hcw g hg
      rw [← nlv_eq_length_leaves, ← nlv_eq_length_leaves] at this; omega
  have hcl : (declConsts (R) (D) hs).length + Gs.length ≤ cnt := by
    rw [length_declConsts]; exact hcnt
  have hs1 : ((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) *
      (((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) * dNb n a z k) ≤
      (pNl n + 1) * ((pNl n + 1) * dNb n a z k) :=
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
    E.normal (stGens fin r s (sharpSeq (dGl n dG) ia))
    (declConsts (R) (D) hs) Gs (fun _ => none) []
    (Dm := dDm n a z k) (Lw := dLw n dG A) (Nb := dNb n a z k) (Ne := blockBound n)
    (B := dB0 n a z k dG cnt A)
    hDm (by unfold dDm; omega) (by omega) hNb hbsw hEn hEw' hsgw hcw'
    (by unfold dB0; omega) (by unfold dB0 dSlots; omega) (by unfold dB0; omega) (by unfold dB0; omega)
    (by unfold dB0; omega) (by unfold dB0; omega) (fun x hx => (hdimsB x hx).trans (by unfold dB0; omega))
  have hG : ∀ g ∈ Gs, cmpLen n * (wlen g.1 + wlen g.2.1) ≤ dGl n dG (sharpSeq (dGl n dG) ia) := fun g hg => by
    have h1 := hcw g hg
    have w1 : wlen g.1 ≤ (leaves g.1).length := by
      rw [← wlen_leaves]; exact List.length_filter_le _ _
    have w2 : wlen g.2.1 ≤ (leaves g.2.1).length := by
      rw [← wlen_leaves]; exact List.length_filter_le _ _
    have := Nat.mul_le_mul_left (cmpLen n) (show wlen g.1 + wlen g.2.1 ≤ dG by omega)
    unfold dGl; omega
  have hdB : dG ≤ dB0 n a z k dG cnt A := by unfold dB0 dLw; omega
  obtain ⟨s₀, A₀, hF, hcount, hrows, hbmw, hsyw, hM⟩ := bim_declFacts_words G.ranges (R) (D) id_zeroRangeOf
    (Z) bs hbs E.normal
    (stGens fin r s (sharpSeq (dGl n dG) ia)) hs Gs rfl hc hx
    (stSpaces (d := DaggerKaroubi.monoidalDagger d) fin r s
      (sharpSeq (dGl n dG) ia)) hA hsg (cmpLen n) (dGl n dG (sharpSeq (dGl n dG) ia))
    (by unfold cmpLen; omega) hEl hH hG
    (DimsInts.pair (n, a, z, k, dG, cnt, litN, extraN))
    (fun _ => pairBndDimsAt A (n, a, z, k, dG, cnt, litN, extraN)) hW hhs hdB le_rfl c hEc.normal
  have hle : s₀.bmaps.length ≤ ∑ t : Option κ × Option κ,
      (EndMatRep.ofBimFunctor G.ranges (dR t.1 ⊗ rem R t.2)).rangeDim
        (throughSpan (real D) (fun w => wlen w ≤ sharpSeq (dGl n dG) ia) (dR t.1 ⊗ rem R t.2)) := by
    rw [hcount]; exact Finset.sum_le_sum fun t _ => hbn t.1 t.2
  refine ⟨s₀, A₀, hF, hrows, ⟨_, hm, hle⟩, hle.trans (Finset.sum_le_sum fun t _ =>
    (EndMatRep.ofBimFunctor G.ranges _).rangeDim_le_card _), ?_, ?_, fun tl extra htl hb => hM tl extra htl hb⟩
  · intro b hb
    obtain ⟨i, j, x, e⟩ := hbmw b hb
    rw [e]; exact (hbw i j x).trans hm
  · intro g hg
    obtain ⟨h, hh, e1, e2⟩ := hsyw g hg
    have h6 : 6 ≤ sharpSeq (dGl n dG) ia := sharpSeq_mono (dGl n dG) (Nat.zero_le ia)
    obtain ⟨w1, w2⟩ := wlen_stGens_le fin hh
    rw [e1, e2]
    exact ⟨(w1.trans (max_le (by omega) le_rfl)).trans hm, (w2.trans (max_le (by omega) le_rfl)).trans hm⟩


end CoreWords

end SymPlGH.Paper.OddMomentSharp
