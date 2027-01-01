module

public import SymPlGH.Decision.Compile.Bal.Univ.BalSymCups

/-!
# Sharp data with a generated symmetry pass the listed checks

Theorem 43.9 with Section 43 and Theorem 45.2, completeness direction on the
bounded route. `exists_balShapeData` asks the symmetric maps to be all target maps and the spaces `H` to
be all maps at every length. Here the symmetric maps are any symmetric spaces `𝒮` containing the listed
generators with the checks of the word lemma (`AppendChecks 𝒮 …`), and the spaces `H` need only be all
maps at total symmetric length at most `Lb`: the context tests of the generators of the whole category
then hold as soon as their encodings stay within that length (`contextTest_of_H`, from the length bound
`wlen_enc_le` of the encodings, with every block of the decompositions of length at most `eb`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Spaces.Fibres

universe u v

section Lengths

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}

/-- The right-nested word of a list of optional letters has as many letters as the list has filled
    entries. -/
theorem wlen_rnest {α : Type} : ∀ l : List (Option α), wlen (rnest l) = (l.filter Option.isSome).length
  | [] => rfl
  | [x] => by cases x <;> rfl
  | x :: y :: l => by
    rw [rnest]
    cases x <;> simp [wlen, wlen_rnest (y :: l), leafO, List.filter_cons, Nat.add_comm]

/-- The number of filled leaves of a word is its length. -/
theorem wlen_leaves {α : Type} : ∀ W : Word α, ((leaves W).filter Option.isSome).length = wlen W
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by simp [leaves, wlen, List.filter_append, wlen_leaves U, wlen_leaves V]

/-- Nesting a word keeps its length. -/
theorem wlen_nest {α : Type} (W : Word α) : wlen (nest W) = wlen W := by
  rw [nest, wlen_rnest, wlen_leaves]

/-- **The encodings stay within the length** `|U| + eb |Y|`. -/
theorem wlen_enc_le (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D) (eb : ℕ) (heb : 1 ≤ eb)
    (hE : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ eb) :
    ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ), ∀ q ∈ enc P E Y i U,
      wlen q.2.1 ≤ wlen U + eb * wlen Y
  | .empty, i, U, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq; simp [wlen]
  | .letter (.inl a), i, U, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq; simp only [wlen]; omega
  | .letter (.inr l), i, U, q, hq => by
    simp only [enc, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    have := hE i l x hx
    simp only [wlen]; omega
  | .tensor Y₁ Y₂, i, U, q, hq => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨p, hp, q', hq', rfl⟩ := hq
    have h1 := wlen_enc_le P E eb heb hE Y₁ i U p hp
    have h2 := wlen_enc_le P E eb heb hE Y₂ p.1 p.2.1 q' hq'
    simp only [wlen, Nat.mul_add] at h1 h2 ⊢
    omega

/-- **Context tests from all maps at bounded length.** -/
theorem contextTest_of_H {𝒮 : SymmetricSpaces D d} {bs : RemainderMaps κ Λ R D}
    {P : LetterPassages κ Λ R D} {E : Decompositions κ Λ R D} (eb Lb : ℕ) (heb : 1 ≤ eb)
    (hE : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ eb)
    (hH : ∀ i U j V, wlen U + wlen V ≤ Lb → H 𝒮 bs i U j V = ⊤)
    {X Y : Word (Λ ⊕ κ)} (g : real (gl R D) X ⟶ real (gl R D) Y) (hlen : eb * (wlen X + wlen Y) ≤ Lb) :
    ContextTest 𝒮 bs P E g := by
  intro i _ q₀ hq₀ q₀' hq₀'
  have h1 := wlen_enc_le P E eb heb hE X i .empty q₀ hq₀
  have h2 := wlen_enc_le P E eb heb hE Y i .empty q₀' hq₀'
  rw [hH _ _ _ _ (by simp only [wlen] at h1 h2; rw [Nat.mul_add] at hlen; omega)]
  exact Submodule.mem_top

end Lengths

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))
  (𝒮 : SymmetricSpaces D d)

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "BD" => balData A₀ dims hcard
local notation "M" => balM dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "Dt" => balDt dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "MS" => mat_of_slot dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

/-- The images of the sharp symmetric maps. -/
abbrev balSB : SymmetricSpaces (shD A₀) (BalObj.monoidalDagger A₀) :=
  𝒮.mapR (balΨ dims e A₀ Φ)

/-- The listed generators are images of sharp symmetric maps. -/
theorem gens_subB (h : AppendChecks 𝒮 bs (centralPassages R Z) E (listGens sg))
    (hsg : ∀ g ∈ sg, g.2.2 ∈ 𝒮.S g.1 g.2.1)
    (U V : Word (SK).shape.Sym) (f : real (M).D U ⟶ real (M).D V) (hf : f ∈ (Dt).gens U V) :
    f ∈ (balSB dims e A₀ Φ 𝒮).S U V := by
  obtain ⟨g, hg, hU, hV, hr⟩ := hf
  subst hU hV
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨y, hy, h1, h2, hslot⟩ := Skel.symGen_mem hg
    obtain ⟨⟨U₀, V₀, f₀⟩, hmem₀, rfl⟩ := List.mem_map.1 hy
    have e1 : (SK).shape.canonS g.1 = wmap boolFin U₀ := by
      rw [h1]; exact canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra U₀
    have e2 : (SK).shape.canonS g.2.1 = wmap boolFin V₀ := by
      rw [h2]; exact canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra V₀
    have hm := MS _ hslot
    revert f hr
    rw [e1, e2]
    intro f hr
    have hf : f = (balΨ dims e A₀ Φ).symR (U := U₀) (V := V₀) rfl rfl f₀ :=
      (M).r.read_injective (hr.trans hm)
    rw [hf]
    exact SymmetricSpaces.mem_mapR_S.2 ⟨f₀, hsg _ hmem₀, rfl⟩
  · simp only [Shape.swapGens, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    have hm := MS _ (slot_swap dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra ⟨a, ha⟩ ⟨b, hb⟩)
    revert f hr
    rw [Model.canonS_pair (s := (SK).shape) ⟨a, ha⟩ ⟨b, hb⟩, Model.canonS_pair (s := (SK).shape) ⟨b, hb⟩ ⟨a, ha⟩]
    intro f hr
    have hf : f = (balP dims e A₀ Φ Z).swap ⟨a, ha⟩ ⟨b, hb⟩ := (M).r.read_injective (hr.trans hm)
    rw [hf]
    exact (h.mapR (Φ := balΨ dims e A₀ Φ)).swap_mem _ _

/-- **The symmetric maps of the data are the images of the sharp symmetric maps.** -/
theorem sym_eqB (h : AppendChecks 𝒮 bs (centralPassages R Z) E (listGens sg))
    (hsg : ∀ g ∈ sg, g.2.2 ∈ 𝒮.S g.1 g.2.1) :
    (Dt).sym = balSB dims e A₀ Φ 𝒮 := by
  refine symmetricSpaces_eq A₀ (funext fun U => funext fun V => le_antisymm ?_ ?_)
  · exact @genS_le (M).C (M).cat (M).mon (M).preadd (M).lin (M).mpre (M).mlin _ (M).D (M).d (Dt).gens _
      (fun U V f hf => gens_subB dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra 𝒮 h hsg U V f hf) U V
  · intro f hf
    refine (h.mapR (Φ := balΨ dims e A₀ Φ)).generated (genS (M).d (Dt).gens) ?_
      (genSpaces (M).d (Dt).gens).id_mem (genSpaces (M).d (Dt).gens).comp_mem
      (genSpaces (M).d (Dt).gens).tensor_mem (genSpaces (M).d (Dt).gens).adjoint_mem
      (genSpaces (M).d (Dt).gens).assoc_mem (genSpaces (M).d (Dt).gens).leftUnitor_mem
      (genSpaces (M).d (Dt).gens).rightUnitor_mem U V hf
    rintro U' V' _ ⟨U₀, V₀, rfl, rfl, f₀, hf₀, rfl⟩
    refine gen_mem_genSpaces _ _ ?_
    have hy : (encW (wmap Bool.toNat U₀), encW (wmap Bool.toNat V₀),
        slotOf dims hcard ((balΨ dims e A₀ Φ).symR (U := U₀) (V := V₀) rfl rfl f₀)) ∈ (SK).sy :=
      List.mem_map.2 ⟨⟨U₀, V₀, f₀⟩, hf₀, rfl⟩
    obtain ⟨c, hc, h1, h2, hslot⟩ := Skel.exists_symGen hy
    refine ⟨c, List.mem_append_left _ hc, ?_, ?_, (MS _ hslot).symm⟩
    · rw [h1]; exact (canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra U₀).symm
    · rw [h2]; exact (canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra V₀).symm

set_option maxHeartbeats 500000 in
/-- **The data pass the checks of the word lemma.** -/
theorem balDt_appendChecksB (h : AppendChecks 𝒮 bs (centralPassages R Z) E (listGens sg))
    (hsg : ∀ g ∈ sg, g.2.2 ∈ 𝒮.S g.1 g.2.1) :
    AppendChecks (Dt).sym (Dt).bs (Dt).P (Dt).E (Dt).gens := by
  have ch' := h.mapR (Φ := balΨ dims e A₀ Φ)
  have hg0 : (Dt).sym.GeneratedBy (Dt).gens := genSpaces_generatedBy _ _
  rw [sym_eqB dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra 𝒮 h hsg] at hg0
  have key : AppendChecks (balSB dims e A₀ Φ 𝒮) (Dt).bs (Dt).P (Dt).E (Dt).gens := by
    refine ⟨?_, ?_, ?_, hg0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ch'.unitary
    · exact ch'.isometric
    · exact ch'.swap_mem
    · exact ch'.pairs
    · exact ch'.adjoints
    · exact ch'.remainder
    · exact ch'.range
    · exact ch'.pfx
    · exact ch'.slides
    · exact fun l U V g hg => qmap_mem ch' (gens_subB dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra 𝒮 h hsg U V g
        hg) l
  rw [sym_eqB dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra 𝒮 h hsg]
  exact key

/-- **The generators of the whole category pass the slide and context tests.** -/
theorem balDt_catTestsB (h : AppendChecks 𝒮 bs (centralPassages R Z) E (listGens sg))
    (hsg : ∀ g ∈ sg, g.2.2 ∈ 𝒮.S g.1 g.2.1)
    (eb Lb : ℕ) (heb : 1 ≤ eb) (hE : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ eb)
    (hH : ∀ i U j V, wlen U + wlen V ≤ Lb → H 𝒮 bs i U j V = ⊤)
    (hG : ∀ g ∈ G, eb * (wlen g.1 + wlen g.2.1) ≤ Lb)
    (X Y : Word ((SK).shape.Sym ⊕ (SK).shape.Rem)) (g : real (gl (M).R (M).D) X ⟶ real (gl (M).R (M).D) Y)
    (hg : g ∈ (Dt).G X Y) :
    (∀ a, SlideWord (Dt).P (.letter a) g) ∧ ContextTest (Dt).sym (Dt).bs (Dt).P (Dt).E g := by
  obtain ⟨c, hc, hX, hY, hr⟩ := hg
  subst hX hY
  obtain ⟨y, hy, h1, h2, hslot⟩ := Skel.catGen_mem hc
  obtain ⟨⟨X₀, Y₀, g₀⟩, hgG, rfl⟩ := List.mem_map.1 hy
  have hm := MS _ hslot
  revert g hr
  rw [h1, h2, canonG_gcodes, canonG_gcodes]
  intro g hr
  let g₁ := (toNest (gl R D) X₀).inv ≫ g₀ ≫ (toNest (gl R D) Y₀).hom
  have hg : g = (balΨ dims e A₀ Φ).map (X := nest X₀) (Y := nest Y₀) g₁ :=
    (M).r.read_injective (hr.trans hm)
  subst hg
  rw [sym_eqB dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra 𝒮 h hsg]
  refine ⟨fun a => ?_, ContextTest.mapR (Φ := balΨ dims e A₀ Φ) (P := centralPassages R Z)
    (contextTest_of_H eb Lb heb hE hH g₁ (by rw [wlen_nest, wlen_nest]; exact hG _ hgG))⟩
  have hs := SlideWord.mapR (Φ := balΨ dims e A₀ Φ) (P := centralPassages R Z)
    (sharp_slideWord Z g₁ (boolFin.symm a))
  simp only [wmap] at hs
  have ha : (boolFin (boolFin.symm a) : Fin 2) = a := boolFin.apply_symm_apply a
  exact ha ▸ hs


end SymPlGH.Decision.Compile.Bal
