module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledRecordFrames

/-!
# Forgetting the label references

See Lemma 17.27. The labelled references of the compiled expression carry the propagation of the labels. Blocks
that see an atom only through its references evaluate on the compiled expression with labelled references as on the
compiled expression with references (`lvalB_compiledRefExprL_forget`, from `lvalB_decorateL_forget`), and the
labelled relation (E) of a set of atoms reads along any map of atoms (`AtomRelL.comap`), in particular along the
forgetting of the label references.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix

/-! ## The labelled evaluation of a decorated expression -/

section Forget

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]

/-- Transport of the words carries equal labelled evaluations to equal labelled evaluations. -/
theorem lvalB_castP_congr {A A' : Type} {inp out : A → List (Fin n)} {inp' out' : A' → List (Fin n)}
    {blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K}
    {blk' : ∀ a, Path Λ (inp' a) → Path Λ (out' a) → Matrix (WordIdx dim (out' a)) (WordIdx dim (inp' a)) K}
    {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') {e : PExpr A inp out u v} {e' : PExpr A' inp' out' u v}
    (h : lvalB blk e = lvalB blk' e') : lvalB blk (castP hu hv e) = lvalB blk' (castP hu hv e') := by
  subst hu; subst hv; exact h

variable {S : CouponSignature n} {nC : ℕ} (f fr : ℕ → TagRefsL nC)
  (B : ∀ a : RefAtom (withReaders S), Path Λ ((withReaders S).input a.1) → Path Λ ((withReaders S).output a.1) →
    Matrix (WordIdx dim ((withReaders S).output a.1)) (WordIdx dim ((withReaders S).input a.1)) K)

/-- **The labelled evaluation of an expression with labelled references, over blocks of the forgotten atoms,** is the
labelled evaluation of the expression with the forgotten references, when every reader carries the references of its
own tag. -/
theorem lvalB_decorateL_forget :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (i t : ℕ),
      (∀ j < tagCount e, (fr (t + j)).1 = Ribbon.readerRefs (t + j)) →
      lvalB (fun a => B (forgetL a)) (decorateL f fr e i t) = lvalB B (decorate (fun j => (f j).1) e i t)
  | _, _, .coupon k, i, t, _ => by
    simp only [decorateL, decorate]
    exact lvalB_castP_congr _ _ rfl
  | _, _, .id w, _, _, _ => rfl
  | _, _, .read a, i, t, h => by
    have h0 := h 0 (by simp [tagCount])
    simp only [add_zero] at h0
    simp only [decorateL, decorate]
    refine lvalB_castP_congr _ _ ?_
    generalize fr t = r at h0 ⊢
    obtain ⟨r₁, r₂⟩ := r
    dsimp only at h0
    subst h0
    rfl
  | _, _, .comp e₁ e₂, i, t, h => by
    have h₁ := lvalB_decorateL_forget e₁ i t (fun j hj => h j (by simp only [tagCount]; omega))
    have h₂ := lvalB_decorateL_forget e₂ (i + couponCount e₁) (t + tagCount e₁) (fun j hj => by
      rw [show t + tagCount e₁ + j = t + (tagCount e₁ + j) by omega]
      exact h _ (by simp only [tagCount]; omega))
    simp only [decorateL, decorate, lvalB]
    rw [h₁, h₂]
  | _, _, .tensor e₁ e₂, i, t, h => by
    have h₁ := lvalB_decorateL_forget e₁ i t (fun j hj => h j (by simp only [tagCount]; omega))
    have h₂ := lvalB_decorateL_forget e₂ (i + couponCount e₁) (t + tagCount e₁) (fun j hj => by
      rw [show t + tagCount e₁ + j = t + (tagCount e₁ + j) by omega]
      exact h _ (by simp only [tagCount]; omega))
    simp only [decorateL, decorate, lvalB]
    rw [h₁, h₂]

end Forget

/-! ## The labelled relation along a map of atoms -/

section Comap

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {n : ℕ} {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin n → ι} {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ}
  {e : Fin d ≃ Fin Dp} {s : Fin n → ℕ} {sd : ℕ} [NeZero sd]

/-- **The labelled relation (E) of a set of atoms along a map of atoms**: the atoms of the preimage of the set, with
the strand matrices, the maps with code legs and the positions of the legs of their images. -/
def AtomRelL.comap {A B : Type} {inpB outB : B → List (Fin n)} (f : A → B) {S : Set B} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ b, Path J₀ (inpB b) → Path J₀ (outB b) →
      Matrix (WordIdx (strandDim (d := sd) s) (outB b)) (WordIdx (strandDim (d := sd) s) (inpB b)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (R : AtomRelL Φ C σ' P κ e s S k M W) :
    AtomRelL Φ C σ' P κ e s (inp := fun a => inpB (f a)) (out := fun a => outB (f a)) (f ⁻¹' S) k
      (fun t a => M t (f a)) W where
  legs a := R.legs (f a)
  idx a := R.idx (f a)
  idx_lt a ha := R.idx_lt (f a) ha
  Ψ a := R.Ψ (f a)
  G a := R.G (f a)
  G_real a := R.G_real (f a)
  dec a := R.dec (f a)
  rel t a ha p q h := R.rel t (f a) ha p q h

end Comap

namespace Ribbon

/-! ## The compiled expression -/

section Compiled

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin T.letters → ℕ} {K : Type} [CommRing K]

/-- **The labelled evaluation of the compiled expression with labelled references, over blocks of the forgotten
atoms,** is the labelled evaluation of the compiled expression with references. -/
theorem lvalB_compiledRefExprL_forget (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (B : ∀ a : RefAtom (withReaders T.signature), Path Λ ((withReaders T.signature).input a.1) →
      Path Λ ((withReaders T.signature).output a.1) →
      Matrix (WordIdx dim ((withReaders T.signature).output a.1)) (WordIdx dim ((withReaders T.signature).input a.1))
        K) :
    lvalB (fun a => B (forgetL a)) (compiledRefExprL ρ cfg groups) = lvalB B (compiledRefExpr ρ cfg groups) := by
  have hreads : ∀ j < tagCount (compiledExpr ρ groups), (compiledReaderRefsL ρ cfg groups (0 + j)).1 =
      readerRefs (0 + j) := fun j hj => by
    rw [Nat.zero_add]
    exact compiledReaderRefsL_fst ρ cfg groups j (by rw [← tagCount_compiledExpr ρ groups hfit]; exact hj)
  have h := lvalB_decorateL_forget (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) B
    (compiledExpr ρ groups) 0 0 hreads
  rw [show (fun j => (compiledRefsL ρ cfg groups j).1) = compiledRefs ρ cfg groups from
    funext fun j => compiledRefsL_fst ρ cfg groups j] at h
  exact h

end Compiled

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
