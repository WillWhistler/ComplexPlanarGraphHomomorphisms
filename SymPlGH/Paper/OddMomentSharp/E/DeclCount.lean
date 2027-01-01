module

public import SymPlGH.Decision.Bounded.PairSkel

/-!
# The number of listed maps of a bounded shape (Theorem 43.9)

The skeleton of a bounded shape in the bimodule realization (`bim_declFacts`) lists one map `b` for each index of
the maps `b : R_i B → R_j` of its sharp data, over all pairs of remainders, the unit included
(`length_bmaps_declShape`). `bim_declFacts_count` is `bim_declFacts` with this count of the listed maps of the
skeleton.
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

/-! ### Counting the listed maps -/

theorem length_numFrom {α : Type} : ∀ (n : ℕ) (l : List α), (numFrom n l).length = l.length
  | _, [] => rfl
  | n, _ :: l => by rw [numFrom, List.length_cons, List.length_cons, length_numFrom (n + 1) l]

theorem length_enumOf (α : Type) [Finite α] : (enumOf α).length = Nat.card α := by
  let _ : Fintype α := Fintype.ofFinite α
  unfold enumOf
  rw [Finset.length_toList, Finset.card_univ]
  exact Nat.card_eq_fintype_card.symm

/-- A sum over the remainder indices, `R₀` first, is the sum over `Option κ`. -/
theorem sum_map_remIdx {κ : Type} [Fintype κ] {n : ℕ} (e : κ ≃ Fin n) (f : Option κ → ℕ) :
    ((remIdx e).map f).sum = ∑ i, f i := by
  rw [remIdx, List.map_cons, List.sum_cons, Fintype.sum_option, List.map_map, ← Fin.sum_univ_def]
  congr 1
  exact Equiv.sum_comp e.symm (fun k => f (some k))

section Count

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

/-- **The listed maps of the skeleton**: one for each index of the maps `b` of the sharp data, over all pairs
of remainders. -/
theorem length_bmaps_declShape :
    (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).bmaps.length =
      ∑ t : Option κ × Option κ, Nat.card (bs.idx t.1 t.2) := by
  show ((numFrom _ (balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).bm).map _).length = _
  rw [List.length_map, length_numFrom]
  dsimp only [balSkel]
  simp only [List.length_flatMap, List.length_map, length_enumOf, sum_map_remIdx]
  rw [Fintype.sum_prod_type]

end Count

/-! ### The skeleton with its count of listed maps -/

section Bim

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
/-- **The skeleton of sharp data in the bimodule realization with declared slots** (Theorems 43.9 and
45.2): for sharp data with conjugate cups passing the checks of the word
lemma with symmetric spaces `𝒮` whose spaces `H` are all maps at symmetric length at most `Lb`, generators `Gs`
whose encodings stay within that length, and a skeleton all of whose numbers are at most `B₀`, the declared
shape with the queries `allQ 2 (hLeaves B₀)` carries the facts `SkelFacts` with any index bound `bnd` above
`B₀ + qBound 2 (hLeaves B₀)`, and every extension of it within the budget has size at most
`shapeNorm ⟨bnd, litN, extraN⟩` and a model of its completion (`SkelModel`). -/
theorem bim_declFacts_count {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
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
      s₀.bmaps.length = ∑ t : Option κ × Option κ, Nat.card (bs.idx t.1 t.2) ∧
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
  refine ⟨(declShape (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs (allQ 2 (hLeaves B₀))), (declA (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z) Z bs hbs E sg (declConsts R D hs) Gs (fun _ => none) [] hs), ?_, length_bmaps_declShape ..
    , ?_⟩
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

end Bim
end SymPlGH.Paper.OddMomentSharp
