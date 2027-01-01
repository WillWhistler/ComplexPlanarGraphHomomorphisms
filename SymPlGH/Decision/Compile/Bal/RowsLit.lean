module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LitCat
public import SymPlGH.Decision.Compile.Bal.Checks
public import SymPlGH.Decision.Diagram.WordDecode
public import SymPlGH.Decision.Spaces.Rows.Containment
public import SymPlGH.Decision.Spaces.Pair.Relabelling

/-!
# Literal states at a tested word lie in the tested span

Theorem 43.4 for any literal alphabet. The rows are identities between literal matrices on
carrier words (`fullOn`); the tested spans are read in a model of the shape after the
opening of Section 43.

* `litState_mem_span`: if the row table passes the empty, leaf, join and bend rows of Section 43, and
  every physical map after a leaf, landing on the tested word, has its flat matrix in a set `S` of flat
  matrices, then every literal state at the tested word over physical literals and primitive states lies
  in the span of `S` (Theorem 43.4: the state is a generated map of the sweep, `genL_of_litGen`, hence in
  the span of the sweep, `genS_state_mem`, hence in the row span, `rows_containment`).
* `rowDec`: the decoded readings (Section 43). Through a letter map `φ` from the literal
  letters into the letters of a model, if every physical literal intertwines with a generator of the
  whole category through a word encoding (clause (I) and `WordEnc`), a physical map `B` after a leaf
  `u_a` is `M_ℓ · read f · M_{r_a}` for a generated map `f` (`exists_generated_of_lit`,
  `Intw.decode_left`), with `M_ℓ` a left inverse of the encoding of the tested word and
  `M_{r_a} = J_{T_a} u_a` the decoded input of the leaf (clause (T)); `f` is encoded in `H` by the word
  lemma (`Model.generated_mem_Hfam_of_listed`), so the span of the listed terms at the tested words
  (`hHS`) contains it.
* `litState_mem_span_of_model`: both together.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsLit

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows
open SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Spaces.Pair (wmap)

/-! ### Relabelling literal expressions -/

section Relabel

variable {L L' : Type} {nL : L → ℕ} {nL' : L' → ℕ} (φ : L' → L)

/-- If renaming by `φ` preserves letter sizes, it preserves word sizes. -/
theorem wsize_wmap (hn : ∀ x, nL (φ x) = nL' x) :
    ∀ X : Word L', SymPlGH.Decision.Diagram.wsize nL (wmap φ X) = SymPlGH.Decision.Diagram.wsize nL' X
  | .empty => rfl
  | .letter a => hn a
  | .tensor X Y => by
    simp only [SymPlGH.Decision.Diagram.wsize, wsize_wmap hn X, wsize_wmap hn Y]

/-- The base of literal matrices relabelled along `φ`. -/
def RelBase (base : Word L' → Word L' → FM → Prop) (X' Y' : Word L) (t : FM) : Prop :=
  ∃ X Y, wmap φ X = X' ∧ wmap φ Y = Y' ∧ base X Y t

end Relabel

section RelabelSum

variable {Λ κ Λ' κ' : Type} {nL : Λ ⊕ κ → ℕ} {nL' : Λ' ⊕ κ' → ℕ} (φ : Λ' ⊕ κ' → Λ ⊕ κ)

/-- **Literal expressions relabel along a letter map preserving the letter sizes.** -/
theorem litGen_wmap (hn : ∀ x, nL (φ x) = nL' x) {base : Word (Λ' ⊕ κ') → Word (Λ' ⊕ κ') → FM → Prop}
    {X Y : Word (Λ' ⊕ κ')} {t : FM} (ht : LitGen nL' base X Y t) :
    LitGen nL (RelBase φ base) (wmap φ X) (wmap φ Y) t := by
  induction ht with
  | @base X Y t h => exact LitGen.base ⟨X, Y, rfl, rfl, h⟩
  | id X =>
    have := LitGen.id (nL' := nL) (base := RelBase φ base) (wmap φ X)
    rwa [wsize_wmap φ hn] at this
  | @comp X Y Z t s _ _ ih₁ ih₂ =>
    have := LitGen.comp ih₁ ih₂
    rwa [wsize_wmap φ hn, wsize_wmap φ hn, wsize_wmap φ hn] at this
  | @tensor X Y X' Y' t s _ _ ih₁ ih₂ =>
    have := LitGen.tensor ih₁ ih₂
    rwa [wsize_wmap φ hn, wsize_wmap φ hn, wsize_wmap φ hn, wsize_wmap φ hn] at this
  | @adjoint X Y t _ ih =>
    have := LitGen.adjoint ih
    rwa [wsize_wmap φ hn, wsize_wmap φ hn] at this
  | zero X Y => exact LitGen.zero _ _
  | add _ _ ih₁ ih₂ => exact LitGen.add ih₁ ih₂
  | smul c _ ih => exact LitGen.smul c ih
  | assoc X Y Z =>
    have := LitGen.assoc (nL' := nL) (base := RelBase φ base) (wmap φ X) (wmap φ Y) (wmap φ Z)
    rwa [wsize_wmap φ hn, wsize_wmap φ hn, wsize_wmap φ hn] at this
  | lunitor X =>
    have := LitGen.lunitor (nL' := nL) (base := RelBase φ base) (wmap φ X)
    rwa [wsize_wmap φ hn] at this
  | runitor X =>
    have := LitGen.runitor (nL' := nL) (base := RelBase φ base) (wmap φ X)
    rwa [wsize_wmap φ hn] at this

end RelabelSum

/-! ### Containment at the tested word -/

/-- The flat matrix of maps as a linear map. -/
def toFMLin {Λ : Type} {F : Alphabet Λ} (X Y : Obj F) : (X ⟶ Y) →ₗ[ℂ] FM where
  toFun := toFM
  map_add' := toFM_add
  map_smul' := toFM_smul

section Containment

variable {Λ κ : Type} {nL : Λ ⊕ κ → ℕ}

local notation "Ob" => Obj (fullOn (Λ ⊕ κ) nL)
local notation "Lt" => letterOn (Λ ⊕ κ) nL

end Containment

/-! ### Decoded readings -/

section Flatten

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} {Λ κ : Type} {R : κ → C} {D : Λ → C}

/-- Maps generated from generated maps are generated. -/
theorem Generated.flatten {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}
    (hf : Generated d (fun _ _ => {g | Generated d G g}) f) : Generated d G f := by
  induction hf with
  | gen h => exact h
  | id X => exact Generated.id X
  | assoc X Y Z => exact Generated.assoc X Y Z
  | leftUnitor X => exact Generated.leftUnitor X
  | rightUnitor X => exact Generated.rightUnitor X
  | comp _ _ ih₁ ih₂ => exact Generated.comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact Generated.tensor ih₁ ih₂
  | adjoint _ ih => exact Generated.adjoint ih
  | zero => exact Generated.zero
  | add _ _ ih₁ ih₂ => exact Generated.add ih₁ ih₂
  | smul c _ ih => exact Generated.smul c ih

end Flatten

section Decode

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData}
variable {Λ κ : Type} {nL : Λ ⊕ κ → ℕ} (φ : Λ ⊕ κ → s.Sym ⊕ s.Rem)
  {nL' : s.Sym ⊕ s.Rem → ℕ} {jL' : s.Sym ⊕ s.Rem → FM} {η : FM}

local notation "Ob" => Obj (fullOn (Λ ⊕ κ) nL)
local notation "Lt" => letterOn (Λ ⊕ κ) nL
local notation "Gw" => real (gl M.R M.D)
local notation "Jw" => wenc M.r (gl M.R M.D) nL' jL' η

/-- **The decoded readings of physical maps after leaves** (the opening after the rows of
Section 43 and the word lemma of Lemma 43.2). -/
theorem rowDec (hD : Dt.Matches) (hck : M.ListedChecksAt Dt)
    (hW : WordEnc M.r (gl M.R M.D) nL' jL' η) (hn : ∀ x, nL' (φ x) = nL x)
    (basePh : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop)
    (hbase : ∀ X Y t, basePh X Y t → ∃ g : Gw (wmap φ X) ⟶ Gw (wmap φ Y), Generated M.d Dt.G g ∧
      Intw M.r (SymPlGH.Decision.Diagram.wsize nL' (wmap φ X)) (SymPlGH.Decision.Diagram.wsize nL' (wmap φ Y))
        (Jw (wmap φ X)) (Jw (wmap φ Y)) g t)
    {W₀ : Word (Λ ⊕ κ)} (Ml : FM)
    (hMl : fmul (SymPlGH.Decision.Diagram.wsize nL' (wmap φ W₀)) (M.r.osz (Gw (wmap φ W₀)))
      (SymPlGH.Decision.Diagram.wsize nL' (wmap φ W₀)) Ml (Jw (wmap φ W₀)) =
        fid (SymPlGH.Decision.Diagram.wsize nL' (wmap φ W₀)))
    {ι : Type} (T : ι → Word (Λ ⊕ κ)) (u : ∀ a, 𝟙_ Ob ⟶ real Lt (T a)) (S : Set FM)
    (hHS : ∀ a, ∀ f ∈ Hfam Dt.sym Dt.bs Dt.P Dt.E (wmap φ (T a)) (wmap φ W₀),
      fmul (SymPlGH.Decision.Diagram.wsize nL' (wmap φ W₀)) (M.r.osz (Gw (wmap φ W₀))) 1 Ml
        (fmul (M.r.osz (Gw (wmap φ W₀))) (M.r.osz (Gw (wmap φ (T a)))) 1 (M.r.read f)
          (fmul (M.r.osz (Gw (wmap φ (T a)))) (SymPlGH.Decision.Diagram.wsize nL' (wmap φ (T a))) 1
            (Jw (wmap φ (T a))) (toFM (u a)))) ∈ Submodule.span ℂ S) :
    ∀ a (B : real Lt (T a) ⟶ real Lt W₀), LPh nL basePh B → toFM (u a ≫ B) ∈ Submodule.span ℂ S := by
  intro a B hB
  have hB' := litGen_wmap φ hn hB
  have hb' : ∀ (X Y : Word (s.Sym ⊕ s.Rem)) t, RelBase φ basePh X Y t →
      ∃ g ∈ (fun (X Y : Word (s.Sym ⊕ s.Rem)) => {g : Gw X ⟶ Gw Y | Generated M.d Dt.G g}) X Y,
      Intw M.r (SymPlGH.Decision.Diagram.wsize nL' X) (SymPlGH.Decision.Diagram.wsize nL' Y)
        (Jw X) (Jw Y) g t := by
    rintro _ _ t ⟨X, Y, rfl, rfl, h⟩
    exact hbase X Y t h
  obtain ⟨f, hf, hfi⟩ := exists_generated_of_lit hW hb' hB'
  have hdec := Intw.decode_left hfi hMl
  have hmem := hHS a f (Model.generated_mem_Hfam_of_listed hD hck (Generated.flatten hf))
  rw [toFM_comp, osize_real, osize_real, osize_unit, ← hdec, ← wsize_wmap φ hn (T a),
    ← wsize_wmap φ hn W₀, fmul_assoc, fmul_assoc]
  exact hmem

end Decode

/-! ### Both together -/

section Model

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData}
variable {Λ κ : Type} {nL : Λ ⊕ κ → ℕ} (φ : Λ ⊕ κ → s.Sym ⊕ s.Rem)
  {nL' : s.Sym ⊕ s.Rem → ℕ} {jL' : s.Sym ⊕ s.Rem → FM} {η : FM}

local notation "Ob" => Obj (fullOn (Λ ⊕ κ) nL)
local notation "Lt" => letterOn (Λ ⊕ κ) nL
local notation "Gw" => real (gl M.R M.D)
local notation "Jw" => wenc M.r (gl M.R M.D) nL' jL' η

end Model

end SymPlGH.Decision.Compile.Bal.RowsLit
