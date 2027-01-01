module

public import SymPlGH.Evaluation.Ordinary.Record.RecordTablesAvg
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerLayers

/-!
# The averaged record identity of the record tables

Lemma 17.27 and Theorem 17.23 (`[D] = tr(D) / |J₀|`).

The record of the compiled expression at a tuple of tags, over the record tables in the regular coordinates of the fibre
(`recMat` with the root scale `1 / |J₀|`, `recTag`), is the average over the exterior labels of the labelled evaluation
of the fibre family of the atoms at that tuple (`recTupleTagged_compiledExpr`):

  `record(e, z) = |J₀|⁻¹ · Σ_x lvalB (fibreBlkΨ (recFam z)) e (x, x)`.

The record is the value of the decorated expression over the atoms of the tables (`value_decorate_closed`); the root is
followed by an expression without sources, along whose atoms the tables intertwine the Kronecker embeddings with the
fibre family (`kronRel_coupon_cast`, `kronRel_reader_cast`), and the closed value of the root followed by the rest is
the sum over the labels at the unit coordinates (`value_comp_kron_closed`). No hypothesis on the reader families is
used: they need not be fibres of generated maps, nor have scalar closed values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp CodeLegs Strand
open Matrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-! ## Transport along equalities of words -/

section Transport

open Ribbon

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- The fibre of a generated map carried along equalities of words is its fibre carried along them. -/
theorem map_listCast_words {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (M : Mat F.dim (ofList σ u) (ofList σ v)) (hM : M ∈ F.homSpan _ _)
    (hM' : listCast (X := fun u v => Mat F.dim (ofList σ u) (ofList σ v)) hu hv M ∈ F.homSpan _ _) (b c : J₀) :
    Φ.map ⟨listCast (X := fun u v => Mat F.dim (ofList σ u) (ofList σ v)) hu hv M, hM'⟩ b c =
      listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv
        (fun b c => Φ.map ⟨M, hM⟩ b c) b c := by
  subst hu hv
  rfl

/-- **Block matrices carried along equalities of words** are the block matrices of the carried blocks. -/
theorem kronBD_cast {u₀ v₀ u v : List (Fin n)} (hu : u₀ = u) (hv : v₀ = v) (s : ℂ)
    (B : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ v₀) a c) (Φ.Idx (ofList σ u₀) a c) ℂ) :
    (s • (kron Φ σ v₀ * BD B * (kron Φ σ u₀)ᴴ)).submatrix (Equiv.cast (congrArg (WordIdx (pdim Φ σ)) hv.symm))
        (Equiv.cast (congrArg (WordIdx (pdim Φ σ)) hu.symm)) =
      s • (kron Φ σ v * BD (fun a c => listCast (X := fun u v => ∀ b c : J₀,
        Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv B a c) * (kron Φ σ u)ᴴ) := by
  subst hu hv
  simp only [Equiv.cast_refl, Equiv.coe_refl, Matrix.submatrix_id_id]
  rfl

/-- **The block matrix of a coupon of a nonempty input word, carried along equalities of words, intertwines the
embeddings with the carried blocks.** -/
theorem kronRel_coupon_cast {u₀ v₀ u v : List (Fin n)} (hu : u₀ = u) (hv : v₀ = v) (hne : u₀ ≠ []) (s : ℂ)
    (B : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ v₀) a c) (Φ.Idx (ofList σ u₀) a c) ℂ) (a c : J₀) :
    (s • (kron Φ σ v₀ * BD B * (kron Φ σ u₀)ᴴ)).submatrix (Equiv.cast (congrArg (WordIdx (pdim Φ σ)) hv.symm))
        (Equiv.cast (congrArg (WordIdx (pdim Φ σ)) hu.symm)) * kronAt Φ σ u a c =
      kronAt Φ σ v a c * (s • listCast (X := fun u v => ∀ b c : J₀,
        Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv B a c) := by
  subst hu hv
  simp only [Equiv.cast_refl, Equiv.coe_refl, Matrix.submatrix_id_id]
  exact kronBD_mul_kronAt Φ σ hne s B a c

/-- **The Kronecker operator of a family on a one-letter word, carried along equalities of words, intertwines the
embeddings with the carried family.** -/
theorem kronRel_reader_cast (x : Fin n) {u v : List (Fin n)} (hu : [x] = u) (hv : [x] = v)
    (M : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [x]) a c) (Φ.Idx (ofList σ [x]) a c) ℂ) (a c : J₀) :
    (readerKron Φ σ x M ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix
        (Equiv.cast (congrArg (WordIdx (pdim Φ σ)) hv.symm)) (Equiv.cast (congrArg (WordIdx (pdim Φ σ)) hu.symm)) *
        kronAt Φ σ u a c =
      kronAt Φ σ v a c * listCast (X := fun u v => ∀ b c : J₀,
        Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv M a c := by
  subst hu hv
  simp only [Equiv.cast_refl, Equiv.coe_refl, Matrix.submatrix_id_id]
  rw [readerKron_kronecker]
  exact kronTot_mul_kronAt Φ σ (List.cons_ne_nil x []) M a c

variable {A : Type} {inp out : A → List (Fin n)}

/-- Casting twice is casting once. -/
theorem castP_castP {u u' u'' v v' v'' : List (Fin n)} (hu : u = u') (hu' : u' = u'') (hv : v = v') (hv' : v' = v'')
    (e : PExpr A inp out u v) : castP hu' hv' (castP hu hv e) = castP (hu.trans hu') (hv.trans hv') e := by
  subst hu hu' hv hv'
  rfl

/-- **The value of an atom from the empty word carried along equalities of words** has the block form of its fibre
value when the atom has the block form of its family. -/
theorem value_castP_atom_kron (X : ∀ k, Matrix (WordIdx (pdim Φ σ) (out k)) (WordIdx (pdim Φ σ) (inp k)) ℂ)
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ) (a : A)
    {u v : List (Fin n)} (hu : inp a = u) (hv : out a = v) (s : ℂ)
    (hX : X a = s • (kron Φ σ (out a) * BD (Ψ a) * (kron Φ σ (inp a))ᴴ)) :
    PExpr.value (pdim Φ σ) X (castP hu hv (PExpr.atom a)) =
      s • (kron Φ σ v * BD (fval Φ σ Ψ (castP hu hv (PExpr.atom a))) * (kron Φ σ u)ᴴ) := by
  subst hu hv
  exact hX

end Transport

/-! ## Decorated expressions without sources -/

section Decorated

variable {n : ℕ} {S : CouponSignature n} (f : ℕ → TagRefs)

/-- Every coupon of an expression satisfies the trivial condition. -/
theorem couponsIn_true : ∀ {u v : List (Fin n)} (e : Expr S u v), CouponsIn (fun _ => True) e
  | _, _, .coupon _ => trivial
  | _, _, .id _ => trivial
  | _, _, .read _ => trivial
  | _, _, .comp e₁ e₂ => ⟨couponsIn_true e₁, couponsIn_true e₂⟩
  | _, _, .tensor e₁ e₂ => ⟨couponsIn_true e₁, couponsIn_true e₂⟩

/-- **The atoms of a decorated expression without sources** are coupons of nonempty input words and readers. -/
theorem atoms_decorate_noSource : ∀ {u v : List (Fin n)} (e : Expr S u v) (i t : ℕ), NoSource e →
    ∀ a ∈ PExpr.atoms (decorate f e i t),
      (∃ k : Fin S.coupons, a.1 = Fin.castAdd n k ∧ S.input k ≠ []) ∨ ∃ x : Fin n, a.1 = Fin.natAdd S.coupons x
  | _, _, .coupon k, i, _, h, a, ha => by
    simp only [decorate, atoms_castP, PExpr.atoms, List.mem_singleton] at ha
    subst ha
    exact Or.inl ⟨k, rfl, h⟩
  | _, _, .id _, _, _, _, a, ha => by simp [decorate, PExpr.atoms] at ha
  | _, _, .read x, _, t, _, a, ha => by
    simp only [decorate, atoms_castP, PExpr.atoms, List.mem_singleton] at ha
    subst ha
    exact Or.inr ⟨x, rfl⟩
  | _, _, .comp e₁ e₂, i, t, h, a, ha => by
    simp only [decorate, PExpr.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · exact atoms_decorate_noSource e₁ i t h.1 a ha
    · exact atoms_decorate_noSource e₂ _ _ h.2 a ha
  | _, _, .tensor e₁ e₂, i, t, h, a, ha => by
    simp only [decorate, PExpr.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · exact atoms_decorate_noSource e₁ i t h.1 a ha
    · exact atoms_decorate_noSource e₂ _ _ h.2 a ha

end Decorated

/-! ## Coupon-wise congruence of values -/

section Coupons

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)

/-- The coupons of an expression without sources have nonempty input words. -/
theorem couponsIn_noSource : ∀ {u v : List (Fin n)} (e : Expr S u v), NoSource e → CouponsIn (fun k => S.input k ≠ []) e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp e₁ e₂, h => ⟨couponsIn_noSource e₁ h.1, couponsIn_noSource e₂ h.2⟩
  | _, _, .tensor e₁ e₂, h => ⟨couponsIn_noSource e₁ h.1, couponsIn_noSource e₂ h.2⟩

/-- Containing only coupons satisfying `p` implies containing only coupons satisfying a weaker `q`. -/
theorem CouponsIn.mono {p q : Fin S.coupons → Prop} (h : ∀ k, p k → q k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), CouponsIn p e → CouponsIn q e
  | _, _, .coupon k, hp => h k hp
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp e₁ e₂, hp => ⟨CouponsIn.mono h e₁ hp.1, CouponsIn.mono h e₂ hp.2⟩
  | _, _, .tensor e₁ e₂, hp => ⟨CouponsIn.mono h e₁ hp.1, CouponsIn.mono h e₂ hp.2⟩

/-- **The value of an expression depends only on the matrices of its coupons.** -/
theorem value_congr_couponsIn {mat mat' : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), CouponsIn (fun k => mat k = mat' k) e →
      Expr.value dim mat e = Expr.value dim mat' e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp e₁ e₂, h => by
    show Expr.value dim mat e₂ * Expr.value dim mat e₁ = Expr.value dim mat' e₂ * Expr.value dim mat' e₁
    rw [value_congr_couponsIn e₁ h.1, value_congr_couponsIn e₂ h.2]
  | _, _, .tensor e₁ e₂, h => by
    show (Expr.value dim mat e₁ ⊗ₖ Expr.value dim mat e₂).submatrix _ _ =
      (Expr.value dim mat' e₁ ⊗ₖ Expr.value dim mat' e₂).submatrix _ _
    rw [value_congr_couponsIn e₁ h.1, value_congr_couponsIn e₂ h.2]

end Coupons

/-- **The root scale**: `1 / |J₀|` at the coupon of the root, `1` at the other coupons. -/
def rootScale (J₀ : Type) [Fintype J₀] {Lp : PlanarCounting.Statement.ExactFieldPresentation}
    {T : TypedRecordTables Lp} {N : ℕ} {W : Type} (ρ : CompiledRoles T N W) (k : Fin T.signature.coupons) : ℂ :=
  if k = ρ.coupon .root then (Fintype.card J₀ : ℂ)⁻¹ else 1

namespace Ribbon

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (P : Fin T.signature.coupons → Prop)
  (gR : ∀ c, P c → Mat F.dim (ofList (someL σ') (T.signature.input c)) (ofList (someL σ') (T.signature.output c)))
  (hgR : ∀ c h, gR c h ∈ F.homSpan _ _)
  {D : ℕ} [NeZero D]
  (R : ∀ x : Fin T.letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)

/-- **The fibre family of the atoms at a tuple of tags** (`atomFamOf`): at a coupon atom the fibre of the map of the
coupon carried to the atom, at a reader atom the reader family at the tag read by its reference. -/
abbrev recFam (zs : List (Fin D)) : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ :=
  atomFamOf Φ σ' (fun a b c => Φ.map ⟨couponAtomMap σ' P gR a, couponAtomMap_mem σ' P gR hgR a⟩ b c)
    (fun x r b c => listEndFib Φ b c (R x (zs.getD r.1.2 0) b c))

/-- At a coupon atom the map of the coupons is the coupon map carried to the words of the atom. -/
theorem couponAtomMap_eq_couponGen (k : Fin T.signature.coupons) (r : TagRefs) :
    couponAtomMap σ' P gR (Fin.castAdd T.letters k, r) =
      listCast (X := fun u v => Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v))
        (withReaders_input_coupon T.signature k).symm (withReaders_output_coupon T.signature k).symm
        (couponGen σ' P gR hgR k).1 := by
  classical
  by_cases h : P k
  · rw [couponAtomMap_coupon σ' P gR k h r]
    simp only [couponGen, h, ↓reduceDIte]
  · have h0 : (couponGen σ' P gR hgR k).1 = 0 := by simp only [couponGen, h, ↓reduceDIte, ZeroMemClass.coe_zero]
    rw [h0]
    simp only [couponAtomMap, Fin.addCases_left, h, ↓reduceDIte]
    have key : ∀ (u v : List (Fin T.letters)) (hu : T.signature.input k = u) (hv : T.signature.output k = v),
        (0 : Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v)) =
          listCast (X := fun u v => Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v)) hu hv 0 := by
      intro u v hu hv
      subst hu hv
      rfl
    exact key _ _ _ _

/-- **At a coupon atom the fibre family is the fibre of the coupon map carried to the words of the atom.** -/
theorem recFam_coupon (zs : List (Fin D)) (k : Fin T.signature.coupons) (r : TagRefs) (b c : J₀) :
    recFam Φ σ' P gR hgR R zs (Fin.castAdd T.letters k, r) b c =
      listCast (X := fun u v => ∀ b c : J₀,
          Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ)
        (withReaders_input_coupon T.signature k).symm (withReaders_output_coupon T.signature k).symm
        (fun b c => Φ.map (couponGen σ' P gR hgR k) b c) b c := by
  rw [recFam, atomFamOf_coupon]
  have hmem := couponAtomMap_mem σ' P gR hgR (Fin.castAdd T.letters k, r)
  have e := couponAtomMap_eq_couponGen σ' P gR hgR k r
  have key : ∀ (M : Mat F.dim (ofList (someL σ') ((withReaders T.signature).input (Fin.castAdd T.letters k)))
      (ofList (someL σ') ((withReaders T.signature).output (Fin.castAdd T.letters k)))) (hM : M ∈ F.homSpan _ _),
      M = listCast (X := fun u v => Mat F.dim (ofList (someL σ') u) (ofList (someL σ') v))
        (withReaders_input_coupon T.signature k).symm (withReaders_output_coupon T.signature k).symm
        (couponGen σ' P gR hgR k).1 → Φ.map ⟨M, hM⟩ b c =
          listCast (X := fun u v => ∀ b c : J₀,
              Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ)
            (withReaders_input_coupon T.signature k).symm (withReaders_output_coupon T.signature k).symm
            (fun b c => Φ.map (couponGen σ' P gR hgR k) b c) b c := by
    intro M hM hMe
    subst hMe
    exact map_listCast_words Φ (someL σ') _ _ _ (couponGen σ' P gR hgR k).2 hM b c
  exact key _ hmem e

/-! ## The averaged record identity -/

variable {N : ℕ} {W : Type} (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **The averaged record identity of the record tables** (Lemmas 17.27 and 17.19): at a tuple of tags, the
record of the compiled expression over the tables in the regular coordinates of the fibre, with the root scale
`1 / |J₀|`, is the average over the exterior labels of the labelled evaluation of the fibre family of the atoms at the
tuple, when the rest after the root has no source. -/
theorem recTupleTagged_compiledExpr (groups : List (Group N W)) (hns : NoSource (compiledRest ρ groups))
    (z : Fin (tagCount (compiledExpr ρ groups)) → Fin D) :
    tupleTagged (compiledExpr ρ groups)
        (fun ℓ => taggedValue (fun _ => D) (pdim Φ (someL σ'))
          (recMat Φ σ' (couponGen σ' P gR hgR) (rootScale J₀ ρ)) (recTag Φ σ' R) (compiledExpr ρ groups) ℓ () ()) z =
      (Fintype.card J₀ : ℂ)⁻¹ * ∑ x : J₀, lvalB (fibreBlkΨ Φ (someL σ') (recFam Φ σ' P gR hgR R (List.ofFn z)))
        (compiledRefExpr ρ cfg groups) (atLabel x, ()) (atLabel x, ()) := by
  classical
  set X := tableAtoms (S := T.signature) (fun _ => D) (pdim Φ (someL σ'))
    (recMat Φ σ' (couponGen σ' P gR hgR) (rootScale J₀ ρ)) (recTag Φ σ' R) (List.ofFn z) with hXdef
  set Ψ := recFam Φ σ' P gR hgR R (List.ofFn z) with hΨdef
  rw [← value_decorate_closed (f := compiledRefs ρ cfg groups) (M := X) (fun _ => le_rfl) (compiledExpr ρ groups)
    (couponsIn_true _) z (atomsAreTables_tableAtoms _ _ _ _ _ (fun _ => True))]
  set k₀ := ρ.coupon .root with hk₀
  have hin₀ : T.signature.input k₀ = [] := by rw [hk₀, ρ.input_eq]; rfl
  have hsc₀ : rootScale J₀ ρ k₀ = (Fintype.card J₀ : ℂ)⁻¹ := by simp [rootScale, hk₀]
  -- the root atom has the block form of its family
  have hX₀ : X (Fin.castAdd T.letters k₀, compiledRefs ρ cfg groups 0) =
      (Fintype.card J₀ : ℂ)⁻¹ • (kron Φ (someL σ') ((withReaders T.signature).output (Fin.castAdd T.letters k₀)) *
        BD (Ψ (Fin.castAdd T.letters k₀, compiledRefs ρ cfg groups 0)) *
        (kron Φ (someL σ') ((withReaders T.signature).input (Fin.castAdd T.letters k₀)))ᴴ) := by
    have hB : (fun b c => listCast (X := fun u v => ∀ b c : J₀,
          Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ)
        (withReaders_input_coupon T.signature k₀).symm (withReaders_output_coupon T.signature k₀).symm
        (fun b c => Φ.map (couponGen σ' P gR hgR k₀) b c) b c) =
        Ψ (Fin.castAdd T.letters k₀, compiledRefs ρ cfg groups 0) :=
      funext fun b => funext fun c => (recFam_coupon Φ σ' P gR hgR R (List.ofFn z) k₀ _ b c).symm
    rw [hXdef, tableAtoms_coupon, recMat, hsc₀, kronBD_cast Φ (someL σ') (withReaders_input_coupon T.signature k₀).symm
      (withReaders_output_coupon T.signature k₀).symm, hB]
  -- the root, carried along the equalities of its words
  have hroot : decorate (compiledRefs ρ cfg groups) (rootExpr ρ) 0 0 =
      castP ((withReaders_input_coupon T.signature k₀).trans (ρ.input_eq .root))
        ((withReaders_output_coupon T.signature k₀).trans rfl)
        (PExpr.atom (Fin.castAdd T.letters k₀, compiledRefs ρ cfg groups 0)) :=
    (decorate_castExpr (compiledRefs ρ cfg groups) (ρ.input_eq .root) rfl (Expr.coupon (ρ.coupon .root)) 0 0).trans
      (castP_castP _ _ _ _ _)
  have hsrc : PExpr.value (pdim Φ (someL σ')) X (decorate (compiledRefs ρ cfg groups) (rootExpr ρ) 0 0) =
      (Fintype.card J₀ : ℂ)⁻¹ • (kron Φ (someL σ') (T.signature.output k₀) *
        BD (fval Φ (someL σ') Ψ (decorate (compiledRefs ρ cfg groups) (rootExpr ρ) 0 0)) *
        (kron Φ (someL σ') [])ᴴ) := by
    rw [hroot]
    exact value_castP_atom_kron Φ (someL σ') X Ψ _ _ _ _ hX₀
  have hrest : ∀ a ∈ PExpr.atoms (decorate (compiledRefs ρ cfg groups) (compiledRest ρ groups)
      (0 + couponCount (rootExpr ρ)) (0 + tagCount (rootExpr ρ))), KronRel Φ (someL σ') X Ψ a := by
    intro a ha
    obtain ⟨i, r⟩ := a
    rcases atoms_decorate_noSource _ _ _ _ hns _ ha with ⟨k, hk, hne⟩ | ⟨x, hx⟩
    · simp only at hk
      subst hk
      have hkk : k ≠ k₀ := fun e => hne (e ▸ hin₀)
      have hsc : rootScale J₀ ρ k = 1 := by simp [rootScale, ← hk₀, hkk]
      intro b c
      rw [hXdef, tableAtoms_coupon, recMat, hsc]
      rw [kronRel_coupon_cast Φ (someL σ') (withReaders_input_coupon T.signature k).symm
        (withReaders_output_coupon T.signature k).symm hne 1 _ b c, one_smul, hΨdef, recFam_coupon]
    · simp only at hx
      subst hx
      intro b c
      have hlt : ((List.ofFn z).getD r.1.2 0).val < D := ((List.ofFn z).getD r.1.2 0).isLt
      rw [hXdef, tableAtoms_reader, dite_eq_left_of_eq_true (eq_true hlt)]
      have htag : recTag Φ σ' R x ⟨((List.ofFn z).getD r.1.2 0).val, hlt⟩ =
          readerKron Φ (someL σ') x fun b c => listEndFib Φ b c (R x ((List.ofFn z).getD r.1.2 0) b c) := rfl
      rw [htag, kronRel_reader_cast Φ (someL σ') x (withReaders_input_reader T.signature x).symm
        (withReaders_output_reader T.signature x).symm, hΨdef]
      unfold recFam
      rw [atomFamOf_reader]
  exact value_comp_kron_closed Φ (someL σ') X Ψ (decorate (compiledRefs ρ cfg groups) (rootExpr ρ) 0 0)
    (decorate (compiledRefs ρ cfg groups) (compiledRest ρ groups) (0 + couponCount (rootExpr ρ))
      (0 + tagCount (rootExpr ρ))) _ hsrc hrest

/-! ## The untagged value -/

section Untagged

variable {𝕜 : Type} [CommRing 𝕜] (dim : Fin T.letters → ℕ)

/-- Scaling the coupon matrices scales the value of an expression by the product of the scales of
    its coupons. -/
theorem value_castExpr_coupon_smul
    (mat mat' : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)
    (k : Fin T.signature.coupons) {u v : List (Fin T.letters)} (hu : T.signature.input k = u)
    (hv : T.signature.output k = v) (s : 𝕜) (h : mat k = s • mat' k) :
    Expr.value dim mat (castExpr hu hv (Expr.coupon k)) = s • Expr.value dim mat' (castExpr hu hv (Expr.coupon k)) := by
  subst hu hv
  exact h

/-- The fibre tables of a coupon carried along equalities of its words are the block matrices of its fibre. -/
theorem value_castExpr_coupon_padMat
    (gen : ∀ k, F.homSpan (ofList (someL σ') (T.signature.input k)) (ofList (someL σ') (T.signature.output k)))
    (k : Fin T.signature.coupons) {u v : List (Fin T.letters)} (hu : T.signature.input k = u)
    (hv : T.signature.output k = v) :
    Expr.value (pdim Φ (someL σ')) (padMat Φ (someL σ') gen) (castExpr hu hv (Expr.coupon k)) =
      kron Φ (someL σ') v * BD (fun a c => Φ.map (physMap F (someL σ') gen (castExpr hu hv (Expr.coupon k))) a c) *
        (kron Φ (someL σ') u)ᴴ := by
  subst hu hv
  show padMat Φ (someL σ') gen k = kron Φ (someL σ') (T.signature.output k) *
    BD (fun a c => Φ.map (physMap F (someL σ') gen (Expr.coupon k)) a c) * (kron Φ (someL σ') (T.signature.input k))ᴴ
  rw [show physMap F (someL σ') gen (Expr.coupon k) = gen k from Subtype.ext (physOf_coupon F (someL σ') gen k)]
  rfl

/-- **The untagged value of the record tables is the physical value** (Lemma 17.19): the value of the compiled
expression over the coupon matrices of the record tables, with the root scale `1 / |J₀|`, is the value of the
compiled expression over the coupon maps, when the rest after the root has no source. -/
theorem recValue_compiledExpr [Nonempty J₀]
    (gC : ∀ k : Fin T.signature.coupons,
      F.homSpan (ofList (someL σ') (T.signature.input k)) (ofList (someL σ') (T.signature.output k)))
    (groups : List (Group N W)) (hns : NoSource (compiledRest ρ groups)) :
    Expr.value (pdim Φ (someL σ')) (recMat Φ σ' gC (rootScale J₀ ρ)) (compiledExpr ρ groups) () () =
      Expr.value (physDim F (someL σ')) (physMat F (someL σ') gC) (compiledExpr ρ groups) () () := by
  set k₀ := ρ.coupon .root with hk₀
  have hin₀ : T.signature.input k₀ = [] := by rw [hk₀, ρ.input_eq]; rfl
  have hrest : Expr.value (pdim Φ (someL σ')) (recMat Φ σ' gC (rootScale J₀ ρ)) (compiledRest ρ groups) =
      Expr.value (pdim Φ (someL σ')) (padMat Φ (someL σ') gC) (compiledRest ρ groups) := by
    refine value_congr_couponsIn _ _ (CouponsIn.mono (fun k hk => ?_) _ (couponsIn_noSource _ hns))
    have hkk : k ≠ k₀ := fun e => hk (e ▸ hin₀)
    simp only [recMat, padMat, rootScale, ← hk₀, hkk, ↓reduceIte, one_smul]
  have hroot : Expr.value (pdim Φ (someL σ')) (recMat Φ σ' gC (rootScale J₀ ρ)) (rootExpr ρ) =
      (Fintype.card J₀ : ℂ)⁻¹ • Expr.value (pdim Φ (someL σ')) (padMat Φ (someL σ') gC) (rootExpr ρ) :=
    value_castExpr_coupon_smul _ _ _ k₀ (ρ.input_eq .root) rfl _ (by simp [recMat, padMat, rootScale, ← hk₀])
  have hfib := fibreValue_comp Φ (someL σ') gC (fibreUnitsOf Φ) (rootExpr ρ)
    (value_castExpr_coupon_padMat Φ σ' gC k₀ (ρ.input_eq .root) rfl) (compiledRest ρ groups) hns
  have hJ : (Fintype.card J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  show (Expr.value (pdim Φ (someL σ')) (recMat Φ σ' gC (rootScale J₀ ρ)) (compiledRest ρ groups) *
      Expr.value (pdim Φ (someL σ')) (recMat Φ σ' gC (rootScale J₀ ρ)) (rootExpr ρ)) () () = _
  rw [hrest, hroot, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  change (Fintype.card J₀ : ℂ)⁻¹ * Expr.value (pdim Φ (someL σ')) (padMat Φ (someL σ') gC)
    (Expr.comp (rootExpr ρ) (compiledRest ρ groups)) () () = _
  rw [hfib, ← mul_assoc, inv_mul_cancel₀ hJ, one_mul]
  rfl

end Untagged

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
