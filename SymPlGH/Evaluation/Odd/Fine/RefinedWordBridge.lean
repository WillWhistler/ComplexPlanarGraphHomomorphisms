module

public import SymPlGH.Evaluation.Odd.Fine.WordOpening
public import SymPlGH.Evaluation.Odd.Fine.WordBridge
public import SymPlGH.Evaluation.Odd.Fine.BalRead
public import SymPlGH.Evaluation.Frames.CodeFamilySum

@[expose] public section

attribute [local simp] Function.swap

/-!
# The words of carriers carried to a reference refined by new codes (Lemmas 13.19 and 15.17)

See Lemmas 13.19 and 15.17.

Let `F` be a family of codes, `G` a family of new codes with mixed crossings `C`, and `F.sum G C` the family of both.
Carriers `P a` of `F` with passages `Q a` of the new codes, braiding with the mixed crossings, are carriers of the
family of both (`Carrier.sum`). Open them at a corner of a slot resolution `R` of `F` and at a corner of a slot
resolution `R'` of `F.sum G C`. The coordinates and the old passages of a word carrier are the same on both sides
(`wordPassed_Y_eq`, `wordPassed_pass_inl`), so a map of the word carriers natural for the codes of both families is
read as a map of the old word carriers (`resHom`), compatibly with composites, identities, sums, scalars, adjoints,
whiskering, associators and unitors.

* `RNat`: a map of words of the old opening is realizable when it opens the reading of such a map;
* `refinedMap`: its realization, the opening of the same map at the refined corner (`rmap_eq`: independent of the map
  chosen, at positive rank);
* `refinedWordBridge`: **the word bridge** of the two openings: functorial, linear, monoidal on the nose,
  compatible with the adjoints, with scale `1` on the reads of the closed arrows (a closed arrow opens a
  scalar of the unit carrier, and the normalised trace reads that scalar on both sides).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces
open scoped Kronecker

theorem cast_prod_mk {A B A' B' : Type} (h₁ : A = A') (h₂ : B = B') (h : (A × B) = (A' × B')) (p : A × B) :
    cast h p = (cast h₁ p.1, cast h₂ p.2) := by
  subst h₁; subst h₂; rfl

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {F : CodeFamily σ} {G : CodeFamily τ} {C : MixedCrossing F G}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {n' : ℕ} {sort' : Fin (n' + 2) → σ ⊕ τ} {k' : ℕ} (R' : (F.sum G C).SlotResolution sort' k') {r' : ℕ}
  {V' : Matrix (Fin k') (Fin r') ℂ} (hV' : CornerData R'.refAlg V') (hp' : V' * V'ᴴ ∈ R'.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (P : ∀ a, F.Carrier (Y a)) (Q : ∀ a, G.Carrier (Y a))
  (bon : ∀ a s t, ProbeHalfBraid (C.mix s t) ((P a).pass s) ((Q a).pass t))
  (bno : ∀ a s t, ProbeHalfBraid (C.mix s t)ᴴ ((Q a).pass t) ((P a).pass s))
  (pass : ∀ a, CPass R V (P a)) (pass' : ∀ a, CPass R' V' (Carrier.sum C (P a) (Q a) (bon a) (bno a)))

set_option hygiene false in
local notation "wP" => wordPassed R hV hp P pass

set_option hygiene false in
local notation "wP'" => wordPassed R' hV' hp' (fun a => Carrier.sum C (P a) (Q a) (bon a) (bno a)) pass'

/-- The coordinates of a word carrier do not depend on the family. -/
theorem wordPassed_Y_eq : ∀ w : Word L, (wP' w).Y = (wP w).Y
  | .empty => rfl
  | .letter _ => rfl
  | .tensor u v => congrArg₂ Prod (wordPassed_Y_eq u) (wordPassed_Y_eq v)

/-- **The passages of the old codes through a word carrier of the family of both are those of the old carrier.** -/
theorem wordPassed_pass_inl : ∀ (w : Word L) (s : σ) (y : (wP' w).Y) (a : F.X s) (b : F.X s) (y' : (wP' w).Y),
    (wP' w).car.pass (Sum.inl s) (y, a) (b, y') =
      (wP w).car.pass s (cast (wordPassed_Y_eq R hV hp R' hV' hp' P Q bon bno pass pass' w) y, a)
        (b, cast (wordPassed_Y_eq R hV hp R' hV' hp' P Q bon bno pass pass' w) y')
  | .empty, _, _, _, _, _ => rfl
  | .letter _, _, _, _, _, _ => rfl
  | .tensor u v, s, y, a, b, y' => by
    change successiveCarrierPassage ((wP' u).car.pass (Sum.inl s)) ((wP' v).car.pass (Sum.inl s)) (y, a) (b, y') =
      successiveCarrierPassage ((wP u).car.pass s) ((wP v).car.pass s) (_, a) (b, _)
    have e : ∀ p : (wP' u).Y × (wP' v).Y,
        cast (wordPassed_Y_eq R hV hp R' hV' hp' P Q bon bno pass pass' (.tensor u v)) p =
          (cast (wordPassed_Y_eq R hV hp R' hV' hp' P Q bon bno pass pass' u) p.1,
            cast (wordPassed_Y_eq R hV hp R' hV' hp' P Q bon bno pass pass' v) p.2) :=
      cast_prod_mk _ _ _
    erw [e y, e y']
    obtain ⟨y₁, y₂⟩ := y
    obtain ⟨y₁', y₂'⟩ := y'
    erw [successiveCarrierPassage_apply, successiveCarrierPassage_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    exact congrArg₂ (· * ·) (wordPassed_pass_inl u s y₁ h b y₁') (wordPassed_pass_inl v s y₂ a h y₂')

set_option hygiene false in
local notation "eY" => wordPassed_Y_eq R hV hp R' hV' hp' P Q bon bno pass pass'

/-- **A matrix of word carriers of the family of both read on the old word carriers.** -/
def wordResMat {X Z : Word L} (M : Matrix (wP' Z).Y (wP' X).Y ℂ) : Matrix (wP Z).Y (wP X).Y ℂ :=
  M.submatrix (cast (eY Z).symm) (cast (eY X).symm)

theorem resMat_apply {X Z : Word L} (M : Matrix (wP' Z).Y (wP' X).Y ℂ) (z : (wP Z).Y) (x : (wP X).Y) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' M z x = M (cast (eY Z).symm z) (cast (eY X).symm x) := rfl

theorem cast_symm_cast {A B : Type} (h : A = B) (a : A) : cast h.symm (cast h a) = a := by subst h; rfl

theorem cast_cast_symm {A B : Type} (h : A = B) (b : B) : cast h (cast h.symm b) = b := by subst h; rfl

/-- The old passages through an old word carrier read through the casts. -/
theorem wordPassed_pass_cast (w : Word L) (s : σ) (y : (wP w).Y) (a b : F.X s) (y' : (wP w).Y) :
    (wP w).car.pass s (y, a) (b, y') =
      (wP' w).car.pass (Sum.inl s) (cast (eY w).symm y, a) (b, cast (eY w).symm y') := by
  rw [wordPassed_pass_inl R hV hp R' hV' hp' P Q bon bno pass pass' w s, cast_cast_symm, cast_cast_symm]

theorem resMat_mul {X Z W : Word L} (M : Matrix (wP' W).Y (wP' Z).Y ℂ) (N : Matrix (wP' Z).Y (wP' X).Y ℂ) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (M * N) =
      wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' M * wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' N
          := by
  ext a b
  simp only [resMat_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv (Equiv.cast (eY Z)) _ _ fun t => by
    simp only [Equiv.cast_apply, cast_symm_cast]

/-- **A matrix natural for the codes of both families is natural for the old codes** on the old word carriers. -/
theorem hom_resMat {X Z : Word L} {M : Matrix (wP' Z).Y (wP' X).Y ℂ}
    (h : CodeFamily.Carrier.Hom (wP' X).car (wP' Z).car M) :
    CodeFamily.Carrier.Hom (wP X).car (wP Z).car (wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' M) := by
  intro s a b
  have e := h (Sum.inl s) a b
  ext z x
  have ez := congrFun (congrFun e (cast (eY Z).symm z)) (cast (eY X).symm x)
  simp only [Matrix.mul_apply, passageBlock] at ez ⊢
  simp only [resMat_apply, wordPassed_pass_cast R hV hp R' hV' hp' P Q bon bno pass pass']
  rw [← Fintype.sum_equiv (Equiv.cast (eY Z)) (fun t => (wP' Z).car.pass (Sum.inl s)
      (cast (eY Z).symm z, a) (b, t) * M t (cast (eY X).symm x)) _ (fun t => by
        simp only [Equiv.cast_apply, cast_symm_cast]),
    ← Fintype.sum_equiv (Equiv.cast (eY X)) (fun t => M (cast (eY Z).symm z) t *
      (wP' X).car.pass (Sum.inl s) (t, a) (b, cast (eY X).symm x)) _ (fun t => by
        simp only [Equiv.cast_apply, cast_symm_cast])]
  exact ez

/-- **A map of the word carriers of the family of both read as a map of the old word carriers.** -/
def resHom {X Z : Word L} (g : wP' X ⟶ wP' Z) : wP X ⟶ wP Z :=
  PassedCarrier.ofMat (wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (PassedCarrier.mat g))
    (hom_resMat R hV hp R' hV' hp' P Q bon bno pass pass' (PassedCarrier.nat g))

theorem cast_t (u v : Word L) (p : (wP (.tensor u v)).Y) :
    cast (eY (.tensor u v)).symm p = (show (wP' (.tensor u v)).Y from (cast (eY u).symm (p : (wP u).Y × (wP v).Y).1,
      cast (eY v).symm (p : (wP u).Y × (wP v).Y).2)) :=
  cast_prod_mk _ _ _ p

theorem wordCast_inj {A B : Type} (h : A = B) {a b : A} : cast h a = cast h b ↔ a = b := by subst h; rfl

theorem resMat_one (X : Word L) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (1 : Matrix (wP' X).Y (wP' X).Y ℂ) = 1 := by
  ext a b
  simp only [resMat_apply, Matrix.one_apply, wordCast_inj]

theorem resMat_add {X Z : Word L} (M N : Matrix (wP' Z).Y (wP' X).Y ℂ) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (M + N) =
      wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' M + wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' N
          := rfl

theorem resMat_smul {X Z : Word L} (c : ℂ) (M : Matrix (wP' Z).Y (wP' X).Y ℂ) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (c • M) =
      c • wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' M := rfl

theorem resMat_zero {X Z : Word L} :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (0 : Matrix (wP' Z).Y (wP' X).Y ℂ) = 0 := rfl

theorem resMat_conjTranspose {X Z : Word L} (M : Matrix (wP' Z).Y (wP' X).Y ℂ) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' Mᴴ = (wordResMat R hV hp R' hV' hp' P Q bon bno pass pass'
        M)ᴴ :=
  rfl

theorem resMat_injective {X Z : Word L} {M N : Matrix (wP' Z).Y (wP' X).Y ℂ}
    (h : wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' M = wordResMat R hV hp R' hV' hp' P Q bon bno pass
        pass' N) :
    M = N := by
  ext a b
  have e := congrFun (congrFun h (cast (eY Z) a)) (cast (eY X) b)
  simpa only [resMat_apply, cast_symm_cast] using e

theorem resMat_kron {X Z X' Z' : Word L} (M : Matrix (wP' Z).Y (wP' X).Y ℂ) (N : Matrix (wP' Z').Y (wP' X').Y ℂ) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (X := .tensor X X') (Z := .tensor Z Z') (M ⊗ₖ N) =
      wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' M ⊗ₖ wordResMat R hV hp R' hV' hp' P Q bon bno pass pass'
          N := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  have e1 : cast (eY (.tensor Z Z')).symm (a, a') = (cast (eY Z).symm a, cast (eY Z').symm a') :=
    cast_prod_mk _ _ _ _
  have e2 : cast (eY (.tensor X X')).symm (b, b') = (cast (eY X).symm b, cast (eY X').symm b') :=
    cast_prod_mk _ _ _ _
  show (M ⊗ₖ N) (cast (eY (.tensor Z Z')).symm (a, a')) (cast (eY (.tensor X X')).symm (b, b')) = _
  exact (congrArg₂ (fun p q => (M ⊗ₖ N) p q) e1 e2).trans rfl

theorem resMat_perm {X Z : Word L} (e' : (wP' X).Y ≃ (wP' Z).Y) (e : (wP X).Y ≃ (wP Z).Y)
    (he : ∀ x, e' (cast (eY X).symm x) = cast (eY Z).symm (e x)) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (Coord.permMatrix e') = Coord.permMatrix e := by
  ext z x
  simp only [resMat_apply, Coord.permMatrix, he, wordCast_inj]

theorem cast_t' (u v : Word L) (p : (wP u).Y) (q : (wP v).Y) :
    cast (eY (.tensor u v)).symm (show (wP (.tensor u v)).Y from (p, q)) =
      (show (wP' (.tensor u v)).Y from (cast (eY u).symm p, cast (eY v).symm q)) :=
  cast_prod_mk _ _ _ _

theorem resMat_assoc (X Y₀ Z : Word L) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (X := .tensor (.tensor X Y₀) Z) (Z := .tensor X (.tensor Y₀ Z))
        (Coord.permMatrix (Equiv.prodAssoc (wP' X).Y (wP' Y₀).Y (wP' Z).Y)) =
      Coord.permMatrix (Equiv.prodAssoc (wP X).Y (wP Y₀).Y (wP Z).Y) := by
  refine resMat_perm R hV hp R' hV' hp' P Q bon bno pass pass' _ _ ?_
  rintro ⟨⟨x, y⟩, z⟩
  rw [cast_t' R hV hp R' hV' hp' P Q bon bno pass pass' (.tensor X Y₀) Z (x, y) z]
  have e1 := cast_t' R hV hp R' hV' hp' P Q bon bno pass pass' X Y₀ x y
  have e2 := cast_t' R hV hp R' hV' hp' P Q bon bno pass pass' X (.tensor Y₀ Z) x (y, z)
  have e3 := cast_t' R hV hp R' hV' hp' P Q bon bno pass pass' Y₀ Z y z
  show Equiv.prodAssoc _ _ _ (cast (eY (.tensor X Y₀)).symm (show (wP (.tensor X Y₀)).Y from (x, y)),
    cast (eY Z).symm z) = cast (eY (.tensor X (.tensor Y₀ Z))).symm (show (wP (.tensor X (.tensor Y₀ Z))).Y from
      (x, (y, z)))
  refine (congrArg (fun p : (wP' (.tensor X Y₀)).Y => Equiv.prodAssoc (wP' X).Y (wP' Y₀).Y (wP' Z).Y
    ((p : (wP' X).Y × (wP' Y₀).Y), cast (eY Z).symm z)) e1).trans (Eq.trans ?_ e2.symm)
  exact congrArg (fun q : (wP' (.tensor Y₀ Z)).Y => ((cast (eY X).symm x, q) : (wP' X).Y × (wP' (.tensor Y₀ Z)).Y))
    e3.symm

theorem resMat_leftUnit (X : Word L) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (X := .tensor .empty X) (Z := X)
        (Coord.permMatrix (Equiv.punitProd (wP' X).Y)) = Coord.permMatrix (Equiv.punitProd (wP X).Y) := by
  refine resMat_perm R hV hp R' hV' hp' P Q bon bno pass pass' _ _ ?_
  rintro ⟨u, x⟩
  rw [cast_t' R hV hp R' hV' hp' P Q bon bno pass pass' .empty X u x]
  rfl

theorem resMat_rightUnit (X : Word L) :
    wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (X := .tensor X .empty) (Z := X)
        (Coord.permMatrix (Equiv.prodPUnit (wP' X).Y)) = Coord.permMatrix (Equiv.prodPUnit (wP X).Y) := by
  refine resMat_perm R hV hp R' hV' hp' P Q bon bno pass pass' _ _ ?_
  rintro ⟨x, u⟩
  rw [cast_t' R hV hp R' hV' hp' P Q bon bno pass pass' X .empty x u]
  rfl

set_option hygiene false in
local notation "res" => resHom R hV hp R' hV' hp' P Q bon bno pass pass'

theorem resHom_mat {X Z : Word L} (g : wP' X ⟶ wP' Z) :
    PassedCarrier.mat (res g) = wordResMat R hV hp R' hV' hp' P Q bon bno pass pass' (PassedCarrier.mat g) := rfl

theorem resHom_comp {X Z W : Word L} (g : wP' X ⟶ wP' Z) (h : wP' Z ⟶ wP' W) : res (g ≫ h) = res g ≫ res h :=
  PassedCarrier.hom_ext (resMat_mul R hV hp R' hV' hp' P Q bon bno pass pass' _ _)

theorem resHom_id (X : Word L) : res (𝟙 (wP' X)) = 𝟙 (wP X) :=
  PassedCarrier.hom_ext (resMat_one R hV hp R' hV' hp' P Q bon bno pass pass' X)

theorem resHom_injective {X Z : Word L} {g h : wP' X ⟶ wP' Z} (e : res g = res h) : g = h :=
  PassedCarrier.hom_ext (resMat_injective R hV hp R' hV' hp' P Q bon bno pass pass'
    (congrArg PassedCarrier.mat e))

theorem resHom_add {X Z : Word L} (g h : wP' X ⟶ wP' Z) : res (g + h) = res g + res h := PassedCarrier.hom_ext rfl

theorem resHom_smul {X Z : Word L} (c : ℂ) (g : wP' X ⟶ wP' Z) : res (c • g) = c • res g := PassedCarrier.hom_ext rfl

theorem resHom_zero {X Z : Word L} : res (0 : wP' X ⟶ wP' Z) = 0 := PassedCarrier.hom_ext rfl

theorem resHom_adj {X Z : Word L} (g : wP' X ⟶ wP' Z) : res (PassedCarrier.adj g) = PassedCarrier.adj (res g) :=
  PassedCarrier.hom_ext rfl

theorem resHom_whiskerLeft (X : Word L) {Y₀ Z : Word L} (g : wP' Y₀ ⟶ wP' Z) :
    resHom R hV hp R' hV' hp' P Q bon bno pass pass' (X := .tensor X Y₀) (Z := .tensor X Z) (wP' X ◁ g) = wP X ◁ res
        g := by
  apply PassedCarrier.hom_ext
  exact (resMat_kron R hV hp R' hV' hp' P Q bon bno pass pass' (1 : Matrix (wP' X).Y (wP' X).Y ℂ)
    (PassedCarrier.mat g)).trans (congrArg (· ⊗ₖ _) (resMat_one R hV hp R' hV' hp' P Q bon bno pass pass' X))

theorem resHom_whiskerRight {Y₀ Z : Word L} (g : wP' Y₀ ⟶ wP' Z) (X : Word L) :
    resHom R hV hp R' hV' hp' P Q bon bno pass pass' (X := .tensor Y₀ X) (Z := .tensor Z X) (g ▷ wP' X) = res g ▷ wP
        X := by
  apply PassedCarrier.hom_ext
  exact (resMat_kron R hV hp R' hV' hp' P Q bon bno pass pass' (PassedCarrier.mat g)
    (1 : Matrix (wP' X).Y (wP' X).Y ℂ)).trans (congrArg (_ ⊗ₖ ·) (resMat_one R hV hp R' hV' hp' P Q bon bno pass
        pass' X))

theorem resHom_assoc (X Y₀ Z : Word L) :
    resHom R hV hp R' hV' hp' P Q bon bno pass pass' (X := .tensor (.tensor X Y₀) Z) (Z := .tensor X (.tensor Y₀ Z))
        (α_ (wP' X) (wP' Y₀) (wP' Z)).hom =
      (α_ (wP X) (wP Y₀) (wP Z)).hom :=
  PassedCarrier.hom_ext (resMat_assoc R hV hp R' hV' hp' P Q bon bno pass pass' X Y₀ Z)

theorem resHom_leftUnitor (X : Word L) :
    resHom R hV hp R' hV' hp' P Q bon bno pass pass' (X := .tensor .empty X) (Z := X) (λ_ (wP' X)).hom = (λ_ (wP
        X)).hom :=
  PassedCarrier.hom_ext (resMat_leftUnit R hV hp R' hV' hp' P Q bon bno pass pass' X)

theorem resHom_rightUnitor (X : Word L) :
    resHom R hV hp R' hV' hp' P Q bon bno pass pass' (X := .tensor X .empty) (Z := X) (ρ_ (wP' X)).hom = (ρ_ (wP
        X)).hom :=
  PassedCarrier.hom_ext (resMat_rightUnit R hV hp R' hV' hp' P Q bon bno pass pass' X)

theorem resHom_inv {X Z : Word L} (i : wP' X ≅ wP' Z) (j : wP X ≅ wP Z) (h : res i.hom = j.hom) :
    res i.inv = j.inv := by
  calc res i.inv = res i.inv ≫ (j.hom ≫ j.inv) := by rw [Iso.hom_inv_id, Category.comp_id]
    _ = res (i.inv ≫ i.hom) ≫ j.inv := by rw [resHom_comp, h, Category.assoc]
    _ = j.inv := by rw [Iso.inv_hom_id, resHom_id, Category.id_comp]

/-! ### The bridge -/

set_option hygiene false in
local notation "A₀" => carrierLetters R hV hp P pass

set_option hygiene false in
local notation "A₁" => carrierLetters R' hV' hp' (fun a => Carrier.sum C (P a) (Q a) (bon a) (bno a)) pass'

/-- A map of words of the old category is realizable when it opens the reading of a map of the word carriers of
the family of both. -/
def RNat {X Z : BalObj A₀} (f : X ⟶ Z) : Prop := ∃ g : wP' X.word ⟶ wP' Z.word, Opens f (res g)

/-- **The realization of a realizable map**: the opening at the refined corner of the map of word carriers. -/
def refinedMap {X Z : BalObj A₀} (f : X ⟶ Z) (h : RNat R hV hp R' hV' hp' P Q bon bno pass pass' f) :
    wcast A₁ X ⟶ wcast A₁ Z :=
  ((wordOpenIso R' hV' hp' (fun a => Carrier.sum C (P a) (Q a) (bon a) (bno a)) pass' X.word).hom ≫
    (carrierOpening R' hV' hp').map h.choose ≫
      (wordOpenIso R' hV' hp' (fun a => Carrier.sum C (P a) (Q a) (bon a) (bno a)) pass' Z.word).inv :
    (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo)

theorem opens_rmap {X Z : BalObj A₀} (f : X ⟶ Z) (h : RNat R hV hp R' hV' hp' P Q bon bno pass pass' f) :
    Opens (refinedMap R hV hp R' hV' hp' P Q bon bno pass pass' f h) h.choose := by
  unfold Opens refinedMap
  change ((wordOpenIso R' hV' hp' _ pass' X.word).hom ≫ (carrierOpening R' hV' hp').map h.choose ≫
    (wordOpenIso R' hV' hp' _ pass' Z.word).inv) ≫ (wordOpenIso R' hV' hp' _ pass' Z.word).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- A map of words is determined by the natural map it opens. -/
theorem opens_left_unique {R₀ : F.SlotResolution sort k} {hV₀ : CornerData R₀.refAlg V} {hp₀ : V * Vᴴ ∈ R₀.refAlg}
    {pass₀ : ∀ a, CPass R₀ V (P a)} {X Z : BalObj (carrierLetters R₀ hV₀ hp₀ P pass₀)} {f f' : X ⟶ Z}
    {g : wordPassed R₀ hV₀ hp₀ P pass₀ X.word ⟶ wordPassed R₀ hV₀ hp₀ P pass₀ Z.word}
    (h : Opens f g) (h' : Opens f' g) : f = f' :=
  (cancel_mono (wordOpenIso R₀ hV₀ hp₀ P pass₀ Z.word).hom).mp (h.trans h'.symm)

/-- A map of words is determined by the natural map it opens, at the refined corner. -/
theorem opens_left_unique' {X Z : BalObj A₁} {f f' : X ⟶ Z} {g : wP' X.word ⟶ wP' Z.word}
    (h : Opens f g) (h' : Opens f' g) : f = f' :=
  (cancel_mono (wordOpenIso R' hV' hp' (fun a => Carrier.sum C (P a) (Q a) (bon a) (bno a)) pass' Z.word).hom).mp
    (h.trans h'.symm)

theorem rmap_eq (hr : 0 < r) {X Z : BalObj A₀} {f : X ⟶ Z} (h : RNat R hV hp R' hV' hp' P Q bon bno pass pass' f)
    {g : wP' X.word ⟶ wP' Z.word} (hg : Opens f (res g)) {f' : wcast A₁ X ⟶ wcast A₁ Z} (hf' : Opens f' g) :
    refinedMap R hV hp R' hV' hp' P Q bon bno pass pass' f h = f' := by
  have e : h.choose = g := resHom_injective R hV hp R' hV' hp' P Q bon bno pass pass'
    (Opens.unique hr h.choose_spec hg)
  have ho := opens_rmap R hV hp R' hV' hp' P Q bon bno pass pass' f h
  rw [e] at ho
  exact opens_left_unique' R' hV' hp' P Q bon bno pass' ho hf'

variable {R hV hp R' hV' hp' P Q bon bno pass pass'}

theorem RNat.of_opens {X Z : BalObj A₀} {f : X ⟶ Z} {g : wP' X.word ⟶ wP' Z.word} (h : Opens f (res g)) :
    RNat R hV hp R' hV' hp' P Q bon bno pass pass' f := ⟨g, h⟩

/-- An endomorphism of the unit carrier is a multiple of the identity. -/
theorem unitCarrier_eq_smul {R₀ : F.SlotResolution sort k} {hV₀ : CornerData R₀.refAlg V} {hp₀ : V * Vᴴ ∈ R₀.refAlg}
    {g : (𝟙_ (PassedCarrier R₀ hV₀ hp₀)) ⟶ 𝟙_ (PassedCarrier R₀ hV₀ hp₀)} :
    g = PassedCarrier.mat g () () • 𝟙 _ := by
  apply PassedCarrier.hom_ext
  ext ⟨⟩ ⟨⟩
  simp

theorem unitCarrier_eq_smul' {g : (𝟙_ (PassedCarrier R' hV' hp')) ⟶ 𝟙_ (PassedCarrier R' hV' hp')} :
    g = PassedCarrier.mat g () () • 𝟙 _ := by
  apply PassedCarrier.hom_ext
  ext ⟨⟩ ⟨⟩
  simp

variable (R hV hp R' hV' hp' P Q bon bno pass pass')

theorem opens_congr {X Z : BalObj A₀} {f : X ⟶ Z} {g₁ g₂ : wP X.word ⟶ wP Z.word} (e : g₁ = g₂) (h : Opens f g₁) :
    Opens f g₂ := e ▸ h

variable (hr : 0 < r) (hr' : 0 < r') (hk : 0 < (cornerRefFrobenius hV).k) (hk' : 0 < (cornerRefFrobenius hV').k)

/-- **The realization of the words of the fine strands at the reference refined by the new codes** (Lemma 15.17): a
map of words is realizable when it opens the reading of a map of word carriers natural for the codes of both families,
and its realization is the opening of that map at the refined corner. The reads of the closed arrows
are kept (scale `1`). -/
def refinedWordBridge : WordBridge A₀ A₁ (balPositiveRead A₀ hk) (balPositiveRead A₁ hk') where
  Nat := RNat R hV hp R' hV' hp' P Q bon bno pass pass'
  map := refinedMap R hV hp R' hV' hp' P Q bon bno pass pass'
  nat_id X := ⟨𝟙 _, opens_congr R hV hp P pass (resHom_id R hV hp R' hV' hp' P Q bon bno pass pass' X.word).symm
      (Opens.id X)⟩
  nat_comp := by
    rintro X Y Z f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a ≫ b, opens_congr R hV hp P pass (resHom_comp R hV hp R' hV' hp' P Q bon bno pass pass' a b).symm
        (ha.comp hb)⟩
  nat_zero X Y := ⟨0, opens_congr R hV hp P pass (resHom_zero R hV hp R' hV' hp' P Q bon bno pass pass').symm
      Opens.zero⟩
  nat_add := by
    rintro X Y f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, opens_congr R hV hp P pass (resHom_add R hV hp R' hV' hp' P Q bon bno pass pass' a b).symm (ha.add
        hb)⟩
  nat_smul := by
    rintro X Y c f ⟨a, ha⟩
    exact ⟨c • a, opens_congr R hV hp P pass (resHom_smul R hV hp R' hV' hp' P Q bon bno pass pass' c a).symm
        (ha.smul c)⟩
  nat_whiskerLeft := by
    rintro X Y Y' f ⟨a, ha⟩
    exact ⟨wP' X.word ◁ a, opens_congr R hV hp P pass (resHom_whiskerLeft R hV hp R' hV' hp' P Q bon bno pass pass'
        X.word a).symm
      (ha.whiskerLeft X)⟩
  nat_whiskerRight := by
    rintro X X' f Y ⟨a, ha⟩
    exact ⟨a ▷ wP' Y.word, opens_congr R hV hp P pass (resHom_whiskerRight R hV hp R' hV' hp' P Q bon bno pass pass'
        a Y.word).symm
      (ha.whiskerRight Y)⟩
  nat_assoc X Y Z := ⟨(α_ _ _ _).hom, opens_congr R hV hp P pass
    (resHom_assoc R hV hp R' hV' hp' P Q bon bno pass pass' X.word Y.word Z.word).symm (Opens.associator X Y Z)⟩
  nat_assoc_inv X Y Z := ⟨(α_ _ _ _).inv, opens_congr R hV hp P pass (resHom_inv R hV hp R' hV' hp' P Q bon bno pass
      pass' _ _
    (resHom_assoc R hV hp R' hV' hp' P Q bon bno pass pass' X.word Y.word Z.word)).symm (Opens.associator_inv X Y Z)⟩
  nat_leftUnitor X := ⟨(λ_ _).hom, opens_congr R hV hp P pass
    (resHom_leftUnitor R hV hp R' hV' hp' P Q bon bno pass pass' X.word).symm (Opens.leftUnitor X)⟩
  nat_leftUnitor_inv X := ⟨(λ_ _).inv, opens_congr R hV hp P pass (resHom_inv R hV hp R' hV' hp' P Q bon bno pass
      pass' _ _
    (resHom_leftUnitor R hV hp R' hV' hp' P Q bon bno pass pass' X.word)).symm (Opens.leftUnitor_inv X)⟩
  nat_rightUnitor X := ⟨(ρ_ _).hom, opens_congr R hV hp P pass
    (resHom_rightUnitor R hV hp R' hV' hp' P Q bon bno pass pass' X.word).symm (Opens.rightUnitor X)⟩
  nat_rightUnitor_inv X := ⟨(ρ_ _).inv, opens_congr R hV hp P pass (resHom_inv R hV hp R' hV' hp' P Q bon bno pass
      pass' _ _
    (resHom_rightUnitor R hV hp R' hV' hp' P Q bon bno pass pass' X.word)).symm (Opens.rightUnitor_inv X)⟩
  nat_adjoint := by
    rintro X Y f ⟨a, ha⟩
    exact ⟨PassedCarrier.adj a, opens_congr R hV hp P pass (resHom_adj R hV hp R' hV' hp' P Q bon bno pass pass' a).symm
      ha.adjoint⟩
  map_id := by
    intro X h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_id R hV hp R' hV' hp' P Q bon bno pass pass' X.word).symm (Opens.id X))
          (Opens.id _)
  map_comp := by
    intro X Y Z f g hf hg h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_comp R hV hp R' hV' hp' P Q bon bno pass pass' _ _).symm
        (hf.choose_spec.comp hg.choose_spec))
      ((opens_rmap R hV hp R' hV' hp' P Q bon bno pass pass' _ hf).comp
        (opens_rmap R hV hp R' hV' hp' P Q bon bno pass pass' _ hg))
  map_add := by
    intro X Y f g hf hg h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_add R hV hp R' hV' hp' P Q bon bno pass pass' _ _).symm
        (hf.choose_spec.add hg.choose_spec))
      ((opens_rmap R hV hp R' hV' hp' P Q bon bno pass pass' _ hf).add
        (opens_rmap R hV hp R' hV' hp' P Q bon bno pass pass' _ hg))
  map_smul := by
    intro X Y c f hf h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_smul R hV hp R' hV' hp' P Q bon bno pass pass' c _).symm
          (hf.choose_spec.smul c))
      ((opens_rmap R hV hp R' hV' hp' P Q bon bno pass pass' _ hf).smul c)
  map_whiskerLeft := by
    intro X Y Y' f hf h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_whiskerLeft R hV hp R' hV' hp' P Q bon bno pass pass' X.word _).symm
        (hf.choose_spec.whiskerLeft X))
      ((opens_rmap R hV hp R' hV' hp' P Q bon bno pass pass' _ hf).whiskerLeft _)
  map_whiskerRight := by
    intro X X' f Y hf h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_whiskerRight R hV hp R' hV' hp' P Q bon bno pass pass' _ Y.word).symm
        (hf.choose_spec.whiskerRight Y))
      ((opens_rmap R hV hp R' hV' hp' P Q bon bno pass pass' _ hf).whiskerRight _)
  map_assoc := by
    intro X Y Z h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_assoc R hV hp R' hV' hp' P Q bon bno pass pass' X.word Y.word Z.word).symm
        (Opens.associator X Y Z)) (Opens.associator _ _ _)
  map_assoc_inv := by
    intro X Y Z h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_inv R hV hp R' hV' hp' P Q bon bno pass pass' _ _
        (resHom_assoc R hV hp R' hV' hp' P Q bon bno pass pass' X.word Y.word Z.word)).symm
        (Opens.associator_inv X Y Z)) (Opens.associator_inv _ _ _)
  map_leftUnitor := by
    intro X h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_leftUnitor R hV hp R' hV' hp' P Q bon bno pass pass' X.word).symm
          (Opens.leftUnitor X))
      (Opens.leftUnitor _)
  map_leftUnitor_inv := by
    intro X h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_inv R hV hp R' hV' hp' P Q bon bno pass pass' _ _
        (resHom_leftUnitor R hV hp R' hV' hp' P Q bon bno pass pass' X.word)).symm (Opens.leftUnitor_inv X))
      (Opens.leftUnitor_inv _)
  map_rightUnitor := by
    intro X h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_rightUnitor R hV hp R' hV' hp' P Q bon bno pass pass' X.word).symm
          (Opens.rightUnitor X))
      (Opens.rightUnitor _)
  map_rightUnitor_inv := by
    intro X h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_inv R hV hp R' hV' hp' P Q bon bno pass pass' _ _
        (resHom_rightUnitor R hV hp R' hV' hp' P Q bon bno pass pass' X.word)).symm (Opens.rightUnitor_inv X))
      (Opens.rightUnitor_inv _)
  map_adjoint := by
    intro X Y f hf h
    exact rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h
      (opens_congr R hV hp P pass (resHom_adj R hV hp R' hV' hp' P Q bon bno pass pass' _).symm hf.choose_spec.adjoint)
      (opens_rmap R hV hp R' hV' hp' P Q bon bno pass pass' _ hf).adjoint
  scale := 1
  scale_pos := one_pos
  read_map z h := by
    have hz := h.choose_spec
    set c := PassedCarrier.mat h.choose () ()
    have eg : h.choose = c • 𝟙 _ := unitCarrier_eq_smul'
    have hz' : Opens z (c • 𝟙 _) := by
      rw [eg, resHom_smul, resHom_id] at hz
      exact hz
    have ez : z = c • 𝟙 _ := opens_left_unique P hz' ((Opens.id _).smul c)
    have em : refinedMap R hV hp R' hV' hp' P Q bon bno pass pass' z h = c • 𝟙 _ :=
      rmap_eq R hV hp R' hV' hp' P Q bon bno pass pass' hr h (by rw [resHom_smul, resHom_id]; exact hz')
        ((Opens.id _).smul c)
    have r1 : (balPositiveRead A₁ hk').read (𝟙 (wcast A₁ (𝟙_ (BalObj A₀)))) = 1 := (balPositiveRead A₁ hk').read_id
    rw [em, ez, map_smul, map_smul, r1, (balPositiveRead A₀ hk).read_id]
    simp

end SymPlGH.Evaluation.Odd.Fine
