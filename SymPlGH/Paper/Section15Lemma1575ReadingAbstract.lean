module

public import SymPlGH.Paper.Section15PiecesT2_1572Coords

/-!
# Lemma 15.75 (T2b), (T2e): a reading of calculi from a transport relation

For two calculi `K`, `K′` on one frame, a relation `h ~ h′` between the maps of `K` (at the cut `e`) and those of `K′`
(at the cut `ẽ` reached), linear, defined on all of `K` with values in `K′`, with zero related only to zero on either
side, and a linear map `τ` carrying every map `h′` of `K′` to a map of `K` related to it (the inverse of the
relation): `τ h′` is the only map of `K` related to `h′`. When the relation respects composition, adjoints, products
and the crossings, and keeps the traces up to the traces of the cuts, `τ` is a reading of `K′` in `K`.

* `CalcTransportRel`: such a relation; `CalcTransportRel.IsInv`: `τ` inverts it;
* `CalcTransportRel.IsInv.eq`: `τ h′` is the only map of `K` related to `h′`;
* `CalcTransportRel.reading`: **the inverse of a transport relation is a reading of the calculi**.

Paper: Lemma 15.75 (T2b) (the transport is a bijection, with the transport along the dual string as its inverse;
it respects sums, composition, products over `𝒩` and adjoints), (T2e) (the carried coordinates).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix
open scoped Kronecker BigOperators

variable {F : MatFrame.{u}}

/-- **A transport relation** between the maps of the calculus `K` and those of `K′`: linear, every map of `K` related
to a map of `K′`, zero related only to zero on either side. -/
structure CalcTransportRel (K K' : CutCalc F) where
  rel : ∀ X X' : F.Obj, Matrix (F.L X') (F.L X) ℂ → Matrix (F.L X') (F.L X) ℂ → Prop
  add : ∀ {X X'} {h₁ h₁' h₂ h₂' : Matrix (F.L X') (F.L X) ℂ}, rel X X' h₁ h₁' → rel X X' h₂ h₂' →
    rel X X' (h₁ + h₂) (h₁' + h₂')
  smul : ∀ {X X'} (c : ℂ) {h h' : Matrix (F.L X') (F.L X) ℂ}, rel X X' h h' → rel X X' (c • h) (c • h')
  exists_rel : ∀ {X X'} (h : Matrix (F.L X') (F.L X) ℂ), h ∈ K.maps X X' → ∃ h' ∈ K'.maps X X', rel X X' h h'
  fst_zero : ∀ {X X'} (h' : Matrix (F.L X') (F.L X) ℂ), h' ∈ K'.maps X X' → rel X X' 0 h' → h' = 0
  snd_zero : ∀ {X X'} (h : Matrix (F.L X') (F.L X) ℂ), h ∈ K.maps X X' → rel X X' h 0 → h = 0

namespace CalcTransportRel

variable {K K' : CutCalc F} (T : CalcTransportRel K K')

theorem rel_sub {X X' : F.Obj} {h₁ h₁' h₂ h₂' : Matrix (F.L X') (F.L X) ℂ} (h1 : T.rel X X' h₁ h₁')
    (h2 : T.rel X X' h₂ h₂') : T.rel X X' (h₁ - h₂) (h₁' - h₂') := by
  have := T.add h1 (T.smul (-1) h2)
  simpa [sub_eq_add_neg] using this

/-- **A linear map inverting the relation**: every map `h′` of `K′` goes to a map of `K` related to `h′`. -/
def IsInv (τ : ∀ X X', Matrix (F.L X') (F.L X) ℂ →ₗ[ℂ] Matrix (F.L X') (F.L X) ℂ) : Prop :=
  ∀ {X X'} (h' : Matrix (F.L X') (F.L X) ℂ), h' ∈ K'.maps X X' → τ X X' h' ∈ K.maps X X' ∧ T.rel X X' (τ X X' h') h'

variable {T} {τ : ∀ X X', Matrix (F.L X') (F.L X) ℂ →ₗ[ℂ] Matrix (F.L X') (F.L X) ℂ}

/-- **`τ h′` is the only map of `K` related to `h′`.** -/
theorem IsInv.eq (hτ : T.IsInv τ) {X X' : F.Obj} {h h' : Matrix (F.L X') (F.L X) ℂ} (hh : h ∈ K.maps X X')
    (hh' : h' ∈ K'.maps X X') (hr : T.rel X X' h h') : τ X X' h' = h := by
  have hs := T.rel_sub (hτ h' hh').2 hr
  rw [sub_self] at hs
  exact sub_eq_zero.mp (T.snd_zero _ ((K.maps X X').sub_mem (hτ h' hh').1 hh) hs)

theorem IsInv.injective (hτ : T.IsInv τ) {X X' : F.Obj} (h' : Matrix (F.L X') (F.L X) ℂ) (hh' : h' ∈ K'.maps X X')
    (h0 : τ X X' h' = 0) : h' = 0 := by
  have hr := (hτ h' hh').2
  rw [h0] at hr
  exact T.fst_zero h' hh' hr

/-- **`τ` is onto the maps of `K`.** -/
theorem IsInv.onto (hτ : T.IsInv τ) {X X' : F.Obj} (h : Matrix (F.L X') (F.L X) ℂ) (hh : h ∈ K.maps X X') :
    ∃ h' ∈ K'.maps X X', τ X X' h' = h := by
  obtain ⟨h', hh', hr⟩ := T.exists_rel h hh
  exact ⟨h', hh', hτ.eq hh hh' hr⟩

/-- **The inverse of a transport relation is a reading of the calculi**: when the maps of both calculi are closed
under composition, adjoints and products and contain the identities and crossings, the identity of `K` is a right
unit and that of `K′` a left unit on their maps, and the relation respects composition, adjoints, products and the
crossings and keeps the traces up to the traces of the cuts, `τ` is a reading of `K′` in `K`. -/
def reading (hτ : T.IsInv τ)
    (comp_mem : ∀ {X X' X''} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L X'') (F.L X') ℂ), f ∈ K.maps X X' →
      g ∈ K.maps X' X'' → g * f ∈ K.maps X X'')
    (comp_mem' : ∀ {X X' X''} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L X'') (F.L X') ℂ), f ∈ K'.maps X X' →
      g ∈ K'.maps X' X'' → g * f ∈ K'.maps X X'')
    (adj_mem : ∀ {X X'} (f : Matrix (F.L X') (F.L X) ℂ), f ∈ K.maps X X' → fᴴ ∈ K.maps X' X)
    (adj_mem' : ∀ {X X'} (f : Matrix (F.L X') (F.L X) ℂ), f ∈ K'.maps X X' → fᴴ ∈ K'.maps X' X)
    (prod_mem : ∀ {X X' Y Y'} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L Y') (F.L Y) ℂ), f ∈ K.maps X X' →
      g ∈ K.maps Y Y' → F.prodMap f g ∈ K.maps (F.prod X Y) (F.prod X' Y'))
    (prod_mem' : ∀ {X X' Y Y'} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L Y') (F.L Y) ℂ), f ∈ K'.maps X X' →
      g ∈ K'.maps Y Y' → F.prodMap f g ∈ K'.maps (F.prod X Y) (F.prod X' Y'))
    (idm_mem : ∀ X, K.idm X ∈ K.maps X X) (idm_mem' : ∀ X, K'.idm X ∈ K'.maps X X)
    (mul_idm : ∀ {X} (f : Matrix (F.L X) (F.L X) ℂ), f ∈ K.maps X X → f * K.idm X = f)
    (idm_mul' : ∀ {X} (f : Matrix (F.L X) (F.L X) ℂ), f ∈ K'.maps X X → K'.idm X * f = f)
    (cross_mem : ∀ X Y, K.cross X Y ∈ K.maps (F.prod X Y) (F.prod Y X))
    (cross_mem' : ∀ X Y, K'.cross X Y ∈ K'.maps (F.prod X Y) (F.prod Y X))
    (rel_comp : ∀ {X X' X''} {f f' : Matrix (F.L X') (F.L X) ℂ} {g g' : Matrix (F.L X'') (F.L X') ℂ},
      f ∈ K.maps X X' → g ∈ K.maps X' X'' → f' ∈ K'.maps X X' → g' ∈ K'.maps X' X'' →
      T.rel X X' f f' → T.rel X' X'' g g' → T.rel X X'' (g * f) (g' * f'))
    (rel_adj : ∀ {X X'} {f f' : Matrix (F.L X') (F.L X) ℂ}, f ∈ K.maps X X' → f' ∈ K'.maps X X' →
      T.rel X X' f f' → T.rel X' X fᴴ f'ᴴ)
    (rel_prod : ∀ {X X' Y Y'} {f f' : Matrix (F.L X') (F.L X) ℂ} {g g' : Matrix (F.L Y') (F.L Y) ℂ},
      f ∈ K.maps X X' → g ∈ K.maps Y Y' → f' ∈ K'.maps X X' → g' ∈ K'.maps Y Y' →
      T.rel X X' f f' → T.rel Y Y' g g' → T.rel (F.prod X Y) (F.prod X' Y') (F.prodMap f g) (F.prodMap f' g'))
    (rel_cross : ∀ X Y, T.rel (F.prod X Y) (F.prod Y X) (K.cross X Y) (K'.cross X Y))
    (cutTrace_ne : K'.cutTrace ≠ 0)
    (rel_trace : ∀ {X} {f f' : Matrix (F.L X) (F.L X) ℂ}, f ∈ K.maps X X → f' ∈ K'.maps X X → T.rel X X f f' →
      K.cutTrace * Matrix.trace f' = K'.cutTrace * Matrix.trace f) :
    CalcReading K K' where
  τ := τ
  maps f hf := (hτ f hf).1
  inj f hf h0 := hτ.injective f hf h0
  comp f g hf hg := hτ.eq (comp_mem _ _ (hτ f hf).1 (hτ g hg).1) (comp_mem' f g hf hg)
    (rel_comp (hτ f hf).1 (hτ g hg).1 hf hg (hτ f hf).2 (hτ g hg).2)
  id X := by
    obtain ⟨h', hh', hr⟩ := T.exists_rel (K.idm X) (idm_mem X)
    have h1 : τ X X h' = K.idm X := hτ.eq (idm_mem X) hh' hr
    have hc := hτ.eq (comp_mem _ _ (hτ h' hh').1 (hτ _ (idm_mem' X)).1) (comp_mem' _ _ hh' (idm_mem' X))
      (rel_comp (hτ h' hh').1 (hτ _ (idm_mem' X)).1 hh' (idm_mem' X) (hτ h' hh').2 (hτ _ (idm_mem' X)).2)
    rw [idm_mul' h' hh', h1] at hc
    rw [← mul_idm _ (hτ _ (idm_mem' X)).1, ← hc]
  adj f hf := hτ.eq (adj_mem _ (hτ f hf).1) (adj_mem' f hf) (rel_adj (hτ f hf).1 hf (hτ f hf).2)
  prod f g hf hg := hτ.eq (prod_mem _ _ (hτ f hf).1 (hτ g hg).1) (prod_mem' f g hf hg)
    (rel_prod (hτ f hf).1 (hτ g hg).1 hf hg (hτ f hf).2 (hτ g hg).2)
  cross X Y := hτ.eq (cross_mem X Y) (cross_mem' X Y) (rel_cross X Y)
  cutTrace_ne := cutTrace_ne
  trace f hf := rel_trace (hτ f hf).1 hf (hτ f hf).2

end CalcTransportRel

end SymPlGH.Paper.Section15Steps
