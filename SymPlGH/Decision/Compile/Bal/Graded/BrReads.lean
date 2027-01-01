module

public import SymPlGH.Decision.Compile.Bal.Graded.BrBase
public import SymPlGH.Decision.Spaces.Graded.GChecks

/-!
# The forms of the grading part read the maps of a grading letter

See Section 44. In a flat reading with the facts of the model on the letter table
(`ModelTab`), the forms of `Checks` read the maps they describe:

* the constructors of `Forms` at given letter lists equal to those of the objects (`Reads.tid'`,
  `Reads.twl'`, `Reads.twr'`, `Reads.tlam'`, `Reads.tlam_i'`, `Reads.trho'`, `Reads.trho_i'`), and the identity
  form reads every map reading as a projection (`Reads.triv'`), so that composites with associators and
  other coherence maps are read by the same forms (`Reads.comp_triv`, `Reads.triv_comp`);
* for a grading letter (`Grading`) whose objects are read as the codes of an entry and whose cup is read by
  the cup slot: the wrap of a map (`rd_fmT`), the contraction (`rd_kapT`), the comparison
  `q_{A,B}` (`rd_muT`) and the two outside actions (`rd_rhoT`, `rd_ellT`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Graded

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}

local notation "Rd" => Reads r mat rows cols

section Prim

variable (hV : ModelTab r mat rows cols V N)
include hV

/-- The identity of a good object is read by the identity form of its letter list. -/
theorem Reads.tid' {X : C} (hX : GoodOb r N X) {l : List ℕ} (hl : r.ol X = l) : Rd (V.tid l) (𝟙 X) := by
  subst hl; exact Reads.tid hV hX

/-- A trivial map out of a good object is read by the identity form of its letter list. -/
theorem Reads.triv' {X Y : C} (hX : GoodOb r N X) {l : List ℕ} (hl : r.ol X = l) {e : X ⟶ Y} (he : r.Triv e) :
    Rd (V.tid l) e := by
  subst hl
  refine ⟨rfl, he.1, ?_⟩
  rw [he.2, ← he.1]
  exact hV.proj X hX

/-- Whiskering a read map on the left by a good object is read by the left whiskering form. -/
theorem Reads.twl' {X : C} (hX : GoodOb r N X) {l : List ℕ} (hl : r.ol X = l) {g : TM} {Y Z : C}
    {ψ : Y ⟶ Z} (hg : Rd g ψ) (hZ : GoodOb r N Z) : Rd (V.twl l g) (X ◁ ψ) := by
  subst hl; exact Reads.twl hV hX hg hZ

/-- Whiskering a read map on the right by a good object is read by the right whiskering form. -/
theorem Reads.twr' {f : TM} {X Y : C} {φ : X ⟶ Y} (hf : Rd f φ) (hY : GoodOb r N Y) {Z : C}
    (hZ : GoodOb r N Z) {l : List ℕ} (hl : r.ol Z = l) : Rd (V.twr f l) (φ ▷ Z) := by
  subst hl; exact Reads.twr hV hf hY hZ

/-- The left unitor of a good object is read by its form. -/
theorem Reads.tlam' {X : C} (hX : GoodOb r N X) {l : List ℕ} (hl : r.ol X = l) : Rd (V.tlam l) (λ_ X).hom := by
  subst hl; exact Reads.tlam hV hX

/-- The inverse left unitor of a good object is read by the adjoint of its form. -/
theorem Reads.tlam_i' {X : C} (hX : GoodOb r N X) {l : List ℕ} (hl : r.ol X = l) :
    Rd (Graded.tadj (V.tlam l)) (λ_ X).inv := by
  rw [← d.adjoint_leftUnitor]; exact Reads.tadj (Reads.tlam' hV hX hl)

/-- The right unitor of a good object is read by its form. -/
theorem Reads.trho' {X : C} (hX : GoodOb r N X) {l : List ℕ} (hl : r.ol X = l) : Rd (V.trho l) (ρ_ X).hom := by
  subst hl; exact Reads.trho hV hX

/-- The inverse right unitor of a good object is read by the adjoint of its form. -/
theorem Reads.trho_i' {X : C} (hX : GoodOb r N X) {l : List ℕ} (hl : r.ol X = l) :
    Rd (Graded.tadj (V.trho l)) (ρ_ X).inv := by
  rw [← d.adjoint_rightUnitor]; exact Reads.tadj (Reads.trho' hV hX hl)

/-- The associator of three good objects is read by its form. -/
theorem Reads.tassoc' {X Y Z : C} (hX : GoodOb r N X) (hY : GoodOb r N Y) (hZ : GoodOb r N Z) {a b c : List ℕ}
    (ha : r.ol X = a) (hb : r.ol Y = b) (hc : r.ol Z = c) : Rd (V.tassoc a b c) (α_ X Y Z).hom := by
  subst ha hb hc; exact Reads.tassoc hV hX hY hZ

/-- The inverse associator of three good objects is read by the associator form `tassoc` of their
    letter lists. -/
theorem Reads.tassoc_i' {X Y Z : C} (hX : GoodOb r N X) (hY : GoodOb r N Y) (hZ : GoodOb r N Z) {a b c : List ℕ}
    (ha : r.ol X = a) (hb : r.ol Y = b) (hc : r.ol Z = c) : Rd (V.tassoc a b c) (α_ X Y Z).inv := by
  subst ha hb hc; exact Reads.tassoc_inv hV hX hY hZ

end Prim

/-- A form reading a map also reads its composite with a map reading as a projection. -/
theorem Reads.comp_triv {t : TM} {X Y Y' : C} {φ : X ⟶ Y} (ht : Rd t φ) {e : Y ⟶ Y'} (he : r.Triv e) :
    Rd t (φ ≫ e) := by
  refine ⟨ht.1, ht.2.1.trans he.1, ?_⟩
  rw [r.read_comp, he.2, ← he.1, r.read_mul_id]
  exact ht.2.2

/-- Precomposing a read map with a trivial map does not change the form reading it. -/
theorem Reads.triv_comp {t : TM} {X X' Y : C} {φ : X ⟶ Y} (ht : Rd t φ) {e : X' ⟶ X} (he : r.Triv e) :
    Rd t (e ≫ φ) := by
  refine ⟨ht.1.trans he.1.symm, ht.2.1, ?_⟩
  rw [r.read_comp, he.2, he.1, r.read_id_mul]
  exact ht.2.2

/-- A form reading a map reads every equal map. -/
theorem Reads.congr {t : TM} {X Y : C} {φ ψ : X ⟶ Y} (ht : Rd t φ) (h : φ = ψ) : Rd t ψ := h ▸ ht

/-- The inverse associator is trivial for the flat reading. -/
theorem triv_assocInv (X Y Z : C) : r.Triv (α_ X Y Z).inv :=
  FlatCat.triv_inv (α_ X Y Z) (FlatCat.triv_assoc X Y Z)

/-- Left whiskering preserves trivial maps. -/
theorem triv_whiskerLeft (X : C) {Y Z : C} {f : Y ⟶ Z} (h : r.Triv f) : r.Triv (X ◁ f) := by
  rw [← MonoidalCategory.id_tensorHom]; exact FlatCat.triv_tensor (FlatCat.triv_id _) h

/-- Right whiskering preserves trivial maps. -/
theorem triv_whiskerRight {Y Z : C} {f : Y ⟶ Z} (h : r.Triv f) (X : C) : r.Triv (f ▷ X) := by
  rw [← MonoidalCategory.tensorHom_id]; exact FlatCat.triv_tensor h (FlatCat.triv_id _)

/-- An object with a nonempty letter list of codes at most `N` is good. -/
theorem GoodOb.of_ol {X : C} {l : List ℕ} (hl : r.ol X = l) (hne : l ≠ []) (hc : ∀ c ∈ l, c ≤ N) :
    GoodOb r N X := ⟨by rw [hl]; exact hne, by rw [hl]; exact hc⟩

/-! ### The maps of a grading letter -/

section Letter

variable (hV : ModelTab r mat rows cols V N) (ℓ : GLetC) (gr : Grading d)
  (hs : r.ol gr.s = [lS ℓ]) (hsb : r.ol gr.sb = [lSb ℓ]) (hcode : lS ℓ ≤ N ∧ lSb ℓ ≤ N)
  (hcup : Reads r mat rows cols (cupT ℓ) gr.cup)
include hV hs hsb hcode

/-- The grading letter object is good. -/
theorem good_s : GoodOb r N gr.s := GoodOb.of_ol hs (by simp) (by simpa using hcode.1)
/-- The conjugate grading letter object is good. -/
theorem good_sb : GoodOb r N gr.sb := GoodOb.of_ol hsb (by simp) (by simpa using hcode.2)

/-- The wrap functor of the grading letter sends good objects to good objects. -/
theorem goodF {X : C} (hX : GoodOb r N X) : GoodOb r N (gr.F X) :=
  (good_s hV ℓ gr hs hsb hcode).tensor (hX.tensor (good_sb hV ℓ gr hs hsb hcode))

/-- The letter list of the wrap of an object is the wrap of its letter list. -/
theorem olF_eq (X : C) : r.ol (gr.F X) = wrapL ℓ (r.ol X) := by
  simp [Grading.F, r.ol_tensor, hs, hsb, wrapL]

/-- The wrap of a read map is read by the wrapped form. -/
theorem rd_fmT {t : TM} {X Y : C} {f : X ⟶ Y} (ht : Rd t f) (hY : GoodOb r N Y) :
    Rd (fmT V ℓ t) (gr.Fm f) :=
  Reads.twl' hV (good_s hV ℓ gr hs hsb hcode) hs
    (Reads.twr' hV ht hY (good_sb hV ℓ gr hs hsb hcode) hsb)
    (hY.tensor (good_sb hV ℓ gr hs hsb hcode))

include hcup

/-- The form `kapT` reads the map `kap` between good objects. -/
theorem rd_kapT {X Y : C} (hX : GoodOb r N X) (hY : GoodOb r N Y) :
    Rd (kapT V ℓ (r.ol X) (r.ol Y)) (gr.kap X Y) := by
  have gs := good_s hV ℓ gr hs hsb hcode
  have gsb := good_sb hV ℓ gr hs hsb hcode
  have hsY : r.ol (gr.s ⊗ Y) = [lS ℓ] ++ r.ol Y := by rw [r.ol_tensor, hs]
  have h1 := Reads.tassoc' hV hX gsb (gs.tensor hY) rfl hsb hsY
  have h2 := Reads.tassoc_i' hV gsb gs hY hsb hs rfl
  have h3 := Reads.twr' hV (Reads.tadj hcup) (GoodOb.unit hV.unit) hY rfl
  have h4 := Reads.tlam' hV hY rfl
  have h := Reads.tcomp h1 (Reads.twl' hV hX rfl (Reads.tcomp (Reads.tcomp h2 h3) h4) hY)
  unfold Graded.kapT Grading.kap
  simpa only [Category.assoc] using h

/-- The tensor structure map of the wrap functor at good objects is read by its form. -/
theorem rd_muT {X Y : C} (hX : GoodOb r N X) (hY : GoodOb r N Y) :
    Rd (muT V ℓ (r.ol X) (r.ol Y)) (gr.mu X Y) := by
  have gs := good_s hV ℓ gr hs hsb hcode
  have gsb := good_sb hV ℓ gr hs hsb hcode
  have hk := rd_kapT hV ℓ gr hs hsb hcode hcup hX (hY.tensor gsb)
  rw [r.ol_tensor, hsb] at hk
  have hA : r.ol (X ⊗ gr.sb) = r.ol X ++ [lSb ℓ] := by rw [r.ol_tensor, hsb]
  have hB : r.ol (gr.F Y) = [lS ℓ] ++ r.ol Y ++ [lSb ℓ] := by
    simp only [Grading.F, r.ol_tensor, hs, hsb, List.append_assoc]
  have h1 := Reads.tassoc' hV gs (hX.tensor gsb) (goodF hV ℓ gr hs hsb hcode hY) hs hA hB
  have h2 := Reads.tassoc_i' hV hX hY gsb rfl rfl hsb
  have h := Reads.tcomp h1 (Reads.twl' hV gs hs (Reads.tcomp hk h2) ((hX.tensor hY).tensor gsb))
  unfold Graded.muT Grading.mu
  exact h

/-- The right structure map of the wrap functor at a good object is read by its form. -/
theorem rd_rhoT {X : C} (hX : GoodOb r N X) :
    Rd (rhoT V ℓ (r.ol X)) (gr.rho X) := by
  have hu := GoodOb.unit (N := N) hV.unit
  have h := rd_muT hV ℓ gr hs hsb hcode hcup hX hu
  rw [ol_unit_zero hV] at h
  exact Reads.tcomp h (rd_fmT hV ℓ gr hs hsb hcode (Reads.trho hV hX) hX)

/-- The left structure map of the wrap functor at a good object is read by its form. -/
theorem rd_ellT {X : C} (hX : GoodOb r N X) :
    Rd (ellT V ℓ (r.ol X)) (gr.ell X) := by
  have hu := GoodOb.unit (N := N) hV.unit
  have h := rd_muT hV ℓ gr hs hsb hcode hcup hu hX
  rw [ol_unit_zero hV] at h
  exact Reads.tcomp h (rd_fmT hV ℓ gr hs hsb hcode (Reads.tlam hV hX) hX)

end Letter

end SymPlGH.Decision.Compile.Bal.Graded
