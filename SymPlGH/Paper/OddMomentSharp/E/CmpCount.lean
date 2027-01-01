module

public import SymPlGH.Paper.OddMomentSharp.E.DeclCount
public import SymPlGH.Paper.OddMomentSharp.E.Remainders
public import SymPlGH.Paper.OddMomentSharp.E.CmpColumn

/-!
# Comparisons with two standard strings (Theorem 43.9)

A comparison of Theorem 43.9 is the decomposition `e_(il)` of a product `R_i R_l` of two remainders into blocks
`R_k B`, a remainder followed by a word in the exchangeable letters. The paper counts the standard strings of a
comparison, each a remainder followed by a string of the exchangeable wire `𝔼 = 1 ⊕ Z⁺ ⊕ Z⁻Z⁻`; the shapes have
the exchangeable letters themselves, so a standard string `R_k 𝔼…` is the group of the blocks ending at `R_k`.

`CmpCount E c`: every comparison has its blocks at at most two remainders, with words of at most `c` letters.
It holds for the decompositions of a pair setup at `c = |Γ| + 2` (`PairSetup.exists_decompositions_tgt`), and it
is kept by the passage to right-nested words, by the removal of a remainder index, and by relabelling.
`CmpRows s c` is the same count on the rows of blocks of a shape, and the skeleton of the bounded pair theorem has
it (`cmpRows_declShape`, `bim_declFacts_cmp`).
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

/-! ### The counts -/

section Defs

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {κ Λ : Type} {R : κ → C} {D : Λ → C}

/-- **Comparisons with two standard strings**: the blocks of every comparison `e_(il)` end at at most two
remainders, and their words have at most `c` letters. -/
def CmpCount (E : Decompositions κ Λ R D) (c : ℕ) : Prop :=
  ∀ i l, ∃ k₁ k₂ : Option κ, ∀ x ∈ E.blocks i l, (x.1 = k₁ ∨ x.1 = k₂) ∧ wlen x.2.1 ≤ c

end Defs

/-- **The rows of blocks of a shape with two standard strings**: in every row of blocks (one comparison) the
remainder codes take at most two values and the words have at most `c` letters. -/
def CmpRows (s : Shape) (c : ℕ) : Prop :=
  ∀ Rw ∈ s.eblocks, ∀ row ∈ Rw, ∃ k₁ k₂ : ℕ, ∀ x ∈ row, (x.1 = k₁ ∨ x.1 = k₂) ∧ wlen (decW x.2.1) ≤ c

theorem wlen_wmap {L L' : Type} (σ : L → L') : ∀ W : Word L, wlen (wmap σ W) = wlen W
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by simp only [wlen, wlen_wmap σ X, wlen_wmap σ Y]

theorem wlen_wN {n : ℕ} : ∀ W : Word (Fin n), wlen (wN W) = wlen W
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by simp only [wN, wlen, wlen_wN X, wlen_wN Y]

theorem mem_numLL_row {α : Type} : ∀ {n : ℕ} {L : List (List α)} {row : List (α × ℕ)},
    row ∈ numLL n L → row.map Prod.fst ∈ L
  | _, [], _, h => by simp [numLL] at h
  | n, l :: L, row, h => by
    simp only [numLL, List.mem_cons] at h
    rcases h with rfl | h
    · rw [map_fst_numFrom]; exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons_of_mem _ (mem_numLL_row h)

theorem mem_numLLL_row {α : Type} : ∀ {n : ℕ} {E : List (List (List α))} {R : List (List (α × ℕ))}
    {row : List (α × ℕ)}, R ∈ numLLL n E → row ∈ R → ∃ R₀ ∈ E, row.map Prod.fst ∈ R₀
  | _, [], _, _, h, _ => by simp [numLLL] at h
  | n, R₀ :: E, R, row, h, hr => by
    simp only [numLLL, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨R₀, List.mem_cons.2 (Or.inl rfl), mem_numLL_row hr⟩
    · obtain ⟨R₁, h₁, h₂⟩ := mem_numLLL_row h hr
      exact ⟨R₁, List.mem_cons_of_mem _ h₁, h₂⟩

/-! ### The count along the constructions -/

section Along

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}

theorem CmpCount.normal {E : Decompositions κ Λ R D} {c : ℕ} (h : CmpCount E c) : CmpCount E.normal c := by
  intro i l
  obtain ⟨k₁, k₂, hk⟩ := h i l
  refine ⟨k₁, k₂, fun x hx => ?_⟩
  obtain ⟨y, hy, e1, -⟩ := Decompositions.mem_normal hx
  obtain ⟨y', hy', -, e2⟩ := Decompositions.wlen_normal hx
  have h1 := (hk y hy).1
  have h2 := (hk y' hy').2
  exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2⟩

/-- The remainder index of a block read without the remainder `R_o`. -/
def resOpt [DecidableEq κ] (o : κ) : Option κ → Option {x // x ≠ o}
  | none => none
  | some k => if h : k = o then none else some ⟨k, h⟩

theorem blockRes_fst [DecidableEq κ] (o : κ) (u : R o ⟶ 𝟙_ C) {A : C} (p : Block R D A) :
    (blockRes o u p).1 = resOpt o p.1 := by
  rcases p with ⟨_ | k, V, f⟩
  · rfl
  · by_cases h : k = o
    · rw [blockRes_pos o u h]
      simp only [resOpt]
      split <;> simp_all
    · rw [blockRes_neg o u h]
      simp only [resOpt]
      split <;> simp_all

theorem CmpCount.restrict [DecidableEq κ] (o : κ) (u : R o ⟶ 𝟙_ C) {E : Decompositions κ Λ R D} {c : ℕ}
    (h : CmpCount E c) : CmpCount (restrictDecomp o u E) c := by
  intro i l
  obtain ⟨k₁, k₂, hk⟩ := h (optEmb o i) l.1
  refine ⟨resOpt o k₁, resOpt o k₂, fun x hx => ?_⟩
  rcases i with _ | i <;>
  · simp only [restrictDecomp] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := hk y hy
    refine ⟨?_, by rw [blockRes_word]; exact h2⟩
    rw [blockRes_fst]
    rcases h1 with e | e <;> rw [e] <;> simp

end Along

section Relabel

universe u v u' v'

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']
variable {dK : MonoidalDagger K} {dK' : MonoidalDagger K'}
variable {κ Λ κ' Λ' : Type} {eΛ : Λ ≃ Λ'} {eκ : κ ≃ κ'}
variable {R : κ → K} {D : Λ → K} {R' : κ' → K'} {D' : Λ' → K'}

theorem CmpCount.mapR (Φ : RelabelFunctor dK dK' (gl R D) (gl R' D') (Sum.map eΛ eκ))
    {E : Decompositions κ Λ R D} {c : ℕ} (h : CmpCount E c) : CmpCount (E.mapR Φ) c := by
  intro i l
  obtain ⟨k₁, k₂, hk⟩ := h (i.map eκ.symm) (eκ.symm l)
  refine ⟨k₁.map eκ, k₂.map eκ, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2⟩ := hk y hy
  refine ⟨?_, ?_⟩
  · change y.1.map eκ = _ ∨ y.1.map eκ = _
    rcases h1 with e | e <;> rw [e] <;> simp
  · change wlen (wmap eΛ y.2.1) ≤ c
    rw [wlen_wmap]; exact h2

end Relabel

/-! ### The rows of blocks of the skeleton -/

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

/-- **The rows of blocks of the skeleton keep the count of the comparisons.** -/
theorem cmpRows_declShape {c : ℕ} (hE : CmpCount E c) :
    CmpRows (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs) c := by
  intro Rw hR row hrow
  change Rw ∈ (numLLL _ (balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra).eb).map
    (List.map (List.map fun x => (x.1.1, x.1.2.1, x.2))) at hR
  obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hR
  obtain ⟨row', hrow', rfl⟩ := List.mem_map.1 hrow
  obtain ⟨R₀, hR₀, hrow₀⟩ := mem_numLLL_row hR' hrow'
  dsimp only [balSkel] at hR₀
  obtain ⟨cc, -, rfl⟩ := List.mem_map.1 hR₀
  obtain ⟨l, -, hl⟩ := List.mem_map.1 hrow₀
  obtain ⟨k₁, k₂, hk⟩ := (hE.mapR (balΨ dims e A₀ Φ)) (fdec (dims.length - 2) cc) l
  refine ⟨fcode k₁, fcode k₂, fun x hx => ?_⟩
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hx
  have hm : y'.1 ∈ row'.map Prod.fst := List.mem_map_of_mem hy'
  rw [← hl] at hm
  obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hm
  obtain ⟨h1, h2⟩ := hk b hb
  have hy1 : y'.1.1 = fcode b.1 := by rw [← hbe]
  have hy2 : y'.1.2.1 = encW (wN b.2.1) := by rw [← hbe]
  refine ⟨?_, ?_⟩
  · show y'.1.1 = fcode k₁ ∨ y'.1.1 = fcode k₂
    rw [hy1]
    rcases h1 with e | e
    · exact Or.inl (congrArg fcode e)
    · exact Or.inr (congrArg fcode e)
  · show wlen (decW y'.1.2.1) ≤ c
    rw [hy2, decW_encW, wlen_wN]; exact h2

end Rows

/-! ### The skeleton with its counts -/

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
/-- **The skeleton of sharp data in the bimodule realization, with its counts** (Theorems 43.9 and 45.2):
`bim_declFacts` with the number of listed maps of the skeleton and, for decompositions whose comparisons end at
two remainders with words of at most `c` letters, the same count on the rows of blocks of the skeleton. -/
theorem bim_declFacts_cmp {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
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
    (cmpRows_declShape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEc), ?_⟩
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
