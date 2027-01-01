module

public import SymPlGH.Evaluation.Ordinary.Record.KronBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFibres
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerLayers

/-!
# The record tables on the total fibres of the letters

Lemma 17.27 (the averaged
trace `[D] = tr(D) / |J₀|`).

The record of a compiled expression is tabulated in the regular coordinates of the fibre. Every letter has the
coordinates of its total fibre, `Fin (pdim x)` (all pairs of labels together); a coupon is the fibre of its map in
Kronecker coordinates, `s_k • K_out B_k^⊕ K_in*` (`recMat`), with the scale `1 / |J₀|` at the root and `1` elsewhere
(`rootScale`); the tag `t` of a letter is the reader family at `t`, read through the letter columns,
`Σ_{b,c} C_{bc} R_t(b,c) C_{bc}*` (`recTag`, `recTag_eq`). The letter columns over all pairs of labels are the numbered
standard basis (`sum_letterCol_mul_conjTranspose`), so the tags resolve the identity when the reader families do
(`recTag_complete`). When a letter keeps a larger word than the range of its reader, the families resolve the range
projection `P` and the remaining part `1 - P` is added to one fixed tag (`recTagA`, `recTagA_complete`).

Along the atoms of an expression decorated with references, the matrices of these tables (`tableAtoms`) intertwine
the Kronecker embeddings with the fibre family of the atoms: at a coupon of a nonempty input word through
`kronRel_kronBD`, at a reader through `kronTot_mul_kronAt` (`kronRel_recTables`).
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

/-! ## The letter columns -/

section Columns

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- **The letter columns over all pairs of labels are the numbered standard basis.** -/
theorem sum_letterCol_mul_conjTranspose (x : Fin n) :
    ∑ b : J₀, ∑ c : J₀, letterCol Φ σ x b c * (letterCol Φ σ x b c)ᴴ = 1 := by
  ext s s'
  have key : ∀ f : TotW Φ (.letter (σ x)) → ℂ,
      ∑ b : J₀, ∑ c : J₀, ∑ i : Φ.Idx (.letter (σ x)) b c, f ⟨(b, c), i⟩ = ∑ p, f p := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, letterCol]
  refine (key fun p => (if s = totEquiv Φ σ x p then (1 : ℂ) else 0) *
    star (if s' = totEquiv Φ σ x p then (1 : ℂ) else 0)).trans ?_
  rw [Fintype.sum_eq_single ((totEquiv Φ σ x).symm s)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, Matrix.one_apply]
    by_cases h : s = s'
    · subst h
      simp
    · simp [Ne.symm h, h]
  · intro p hp
    have : s ≠ totEquiv Φ σ x p := fun h => hp (by rw [h, Equiv.symm_apply_apply])
    simp [this]

/-- **The Kronecker operators of families on a nonempty word multiply as the families.** -/
theorem kronTot_mul {w : List (Fin n)} (hw : w ≠ [])
    (M N : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ w) a c) (Φ.Idx (ofList σ w) a c) ℂ) :
    kronTot Φ σ w M * kronTot Φ σ w N = kronTot Φ σ w fun a c => M a c * N a c := by
  rw [show kronTot Φ σ w (fun a c => M a c * N a c) =
      ∑ a, ∑ c, kronAt Φ σ w a c * (M a c * N a c) * (kronAt Φ σ w a c)ᴴ from rfl,
    show kronTot Φ σ w N = ∑ a, ∑ c, kronAt Φ σ w a c * N a c * (kronAt Φ σ w a c)ᴴ from rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kronTot_mul_kronAt Φ σ hw M, Matrix.mul_assoc (kronAt Φ σ w a c)]

/-- **The Kronecker operators of families on a one-letter word multiply as the families.** -/
theorem readerKron_mul (x : Fin n) (M N : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [x]) a c) (Φ.Idx (ofList σ [x]) a c) ℂ) :
    readerKron Φ σ x M * readerKron Φ σ x N = readerKron Φ σ x fun a c => M a c * N a c := by
  ext s s'
  rw [readerKron, ← kronTot_mul Φ σ (List.cons_ne_nil x []) M N, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rfl

end Columns

/-! ## Blocks on a word followed by the empty word -/

namespace CodeLegs

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Y : Word (Option ι)} (a c : J₀)

/-- The inverse unitor of a word followed by the empty word, after the unitor, is the identity. -/
theorem map_unitR_symm_mul :
    Φ.map ⟨_, mem_unitR_symm Y⟩ a c * Φ.map ⟨_, mem_unitR' Y⟩ a c = 1 := by
  rw [← Φ.map_comp ⟨_, mem_unitR' Y⟩ ⟨_, mem_unitR_symm Y⟩ a c, ← Φ.map_one (.tensor Y .empty) a c]
  exact map_congr' (ofEquiv_symm_mul_self' (Equiv.prodUnique (Index F.dim Y) Unit)) _ _ a c

/-- The total-fibre extension of endomorphisms is multiplicative. -/
theorem listEndFib_mul (M N : Matrix (Φ.Idx Y a c) (Φ.Idx Y a c) ℂ) :
    listEndFib Φ a c (M * N) = listEndFib Φ a c M * listEndFib Φ a c N := by
  simp only [listEndFib, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Φ.map ⟨_, mem_unitR' Y⟩ a c), map_unitR_mul_symm, Matrix.one_mul]

end CodeLegs

/-! ## Tables on the signature of other tables -/

section Copy

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} (T : TypedRecordTables Lp)
  {L' : PlanarCounting.Statement.ExactFieldPresentation}

/-- **Tables on the letters and the signature of `T`** with other dimensions, matrices and tags (two tables on the
same signature). -/
def TypedRecordTables.withData (dim : Fin T.letters → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) L'.K)
    (readers : Fin T.letters → ℕ) (tag : ∀ a, Fin (readers a) → Matrix (Fin (dim a)) (Fin (dim a)) L'.K)
    (complete : ∀ a, ∑ i, tag a i = 1) : TypedRecordTables L' where
  letters := T.letters
  dim := dim
  signature := T.signature
  mat := mat
  readers := readers
  tag := tag
  complete := complete

end Copy

/-! ## Projections of the letters and the remaining part of a tag -/

section WordProj

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ}
  (Pk : ∀ a, Matrix (Fin (dim a)) (Fin (dim a)) 𝕜)

/-- **The projection of a word**: the Kronecker product of the projections of its letters. -/
def recWordProj : ∀ u : List (Fin n), Matrix (WordIdx dim u) (WordIdx dim u) 𝕜
  | [] => 1
  | a :: w => Pk a ⊗ₖ recWordProj w

/-- The record word projections are idempotent when the letter projections are. -/
theorem recWordProj_idem (hP : ∀ a, Pk a * Pk a = Pk a) : ∀ u, recWordProj Pk u * recWordProj Pk u = recWordProj Pk u
  | [] => Matrix.one_mul 1
  | a :: w => by
    show (Pk a ⊗ₖ recWordProj Pk w) * (Pk a ⊗ₖ recWordProj Pk w) = Pk a ⊗ₖ recWordProj Pk w
    rw [← Matrix.mul_kronecker_mul, hP a, recWordProj_idem hP w]

/-- **The projection of a concatenation** is the Kronecker product of the projections of its parts. -/
theorem recWordProj_append : ∀ u u' : List (Fin n), recWordProj Pk (u ++ u') =
    (recWordProj Pk u ⊗ₖ recWordProj Pk u').submatrix (appendEquiv dim u u') (appendEquiv dim u u')
  | [], u' => by
    ext i j
    show recWordProj Pk u' i j = (1 : Matrix Unit Unit 𝕜) () () * recWordProj Pk u' i j
    rw [Matrix.one_apply_eq, one_mul]
  | a :: w, u' => by
    ext ⟨ia, i⟩ ⟨ja, j⟩
    show Pk a ia ja * recWordProj Pk (w ++ u') i j = _
    rw [recWordProj_append w u', Matrix.submatrix_apply, Matrix.submatrix_apply, appendEquiv_cons_apply,
      appendEquiv_cons_apply]
    simp only [recWordProj, Matrix.kroneckerMap_apply]
    ring

/-- Composition keeps the projections (the composition step of `taggedValue_wordProj`). -/
theorem comp_proj_aux {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (A A' : Matrix β α 𝕜)
    (B B' : Matrix γ β 𝕜) (Pu : Matrix α α 𝕜) (Pv : Matrix β β 𝕜) (Pw : Matrix γ γ 𝕜) (h1 : A' * Pu = A * Pu)
    (h2 : A * Pu = Pv * A * Pu) (h3 : B' * Pv = B * Pv) (h4 : B * Pv = Pw * B * Pv) :
    B' * A' * Pu = B * A * Pu ∧ B * A * Pu = Pw * (B * A) * Pu := by
  constructor
  · calc B' * A' * Pu = B' * (A' * Pu) := Matrix.mul_assoc _ _ _
      _ = B' * (Pv * A * Pu) := by rw [h1, h2]
      _ = B' * Pv * (A * Pu) := by rw [Matrix.mul_assoc Pv, ← Matrix.mul_assoc]
      _ = B * Pv * (A * Pu) := by rw [h3]
      _ = B * (Pv * A * Pu) := by rw [Matrix.mul_assoc B, Matrix.mul_assoc Pv]
      _ = B * A * Pu := by rw [← h2, Matrix.mul_assoc]
  · calc B * A * Pu = B * (Pv * A * Pu) := by rw [Matrix.mul_assoc, h2]
      _ = B * Pv * (A * Pu) := by rw [Matrix.mul_assoc Pv, ← Matrix.mul_assoc]
      _ = Pw * B * Pv * (A * Pu) := by rw [h4]
      _ = Pw * B * (Pv * A * Pu) := by rw [Matrix.mul_assoc (Pw * B), Matrix.mul_assoc Pv]
      _ = Pw * (B * A) * Pu := by rw [← h2, ← Matrix.mul_assoc, Matrix.mul_assoc Pw]

variable (readers : Fin n → ℕ) (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (tag tag' : ∀ a, Fin (readers a) → Matrix (Fin (dim a)) (Fin (dim a)) 𝕜)

/-- **Tags differing off the projections give the same values on the projected inputs**: when every
coupon maps the projected input into the projected output, and the tags `tag'` agree with `tag` on the projections,
which `tag` maps into themselves, the values at `tag'` and at `tag` agree on the projected input, and the value at
`tag` maps the projected input into the projected output. -/
theorem taggedValue_wordProj (hP : ∀ a, Pk a * Pk a = Pk a)
    (htag : ∀ a i, tag' a i * Pk a = tag a i * Pk a) (htagP : ∀ a i, tag a i * Pk a = Pk a * tag a i * Pk a) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      CouponsIn (fun k => mat k * recWordProj Pk (S.input k) =
        recWordProj Pk (S.output k) * mat k * recWordProj Pk (S.input k)) e →
      ∀ ℓ : Tags readers e,
        taggedValue readers dim mat tag' e ℓ * recWordProj Pk u =
          taggedValue readers dim mat tag e ℓ * recWordProj Pk u ∧
        taggedValue readers dim mat tag e ℓ * recWordProj Pk u =
          recWordProj Pk v * taggedValue readers dim mat tag e ℓ * recWordProj Pk u
  | _, _, .coupon _, h, _ => ⟨rfl, h⟩
  | _, _, .id w, _, _ => by
    refine ⟨rfl, ?_⟩
    show (1 : Matrix _ _ 𝕜) * recWordProj Pk w = recWordProj Pk w * 1 * recWordProj Pk w
    rw [Matrix.one_mul, Matrix.mul_one, recWordProj_idem Pk hP]
  | _, _, .read a, _, i => by
    have h1 : recWordProj Pk [a] = Pk a ⊗ₖ (1 : Matrix Unit Unit 𝕜) := rfl
    show (tag' a i ⊗ₖ (1 : Matrix Unit Unit 𝕜)) * recWordProj Pk [a] = (tag a i ⊗ₖ (1 : Matrix Unit Unit 𝕜)) *
        recWordProj Pk [a] ∧ (tag a i ⊗ₖ (1 : Matrix Unit Unit 𝕜)) * recWordProj Pk [a] =
          recWordProj Pk [a] * (tag a i ⊗ₖ (1 : Matrix Unit Unit 𝕜)) * recWordProj Pk [a]
    rw [h1, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, htag a i, htagP a i, Matrix.mul_one, Matrix.mul_one]
    exact ⟨rfl, rfl⟩
  | _, _, .comp f g, h, ℓ => by
    obtain ⟨hf1, hf2⟩ := taggedValue_wordProj hP htag htagP f h.1 ℓ.1
    obtain ⟨hg1, hg2⟩ := taggedValue_wordProj hP htag htagP g h.2 ℓ.2
    exact comp_proj_aux _ _ _ _ _ _ _ hf1 hf2 hg1 hg2
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ => by
    obtain ⟨hf1, hf2⟩ := taggedValue_wordProj hP htag htagP f h.1 ℓ.1
    obtain ⟨hg1, hg2⟩ := taggedValue_wordProj hP htag htagP g h.2 ℓ.2
    show (taggedValue readers dim mat tag' f ℓ.1 ⊗ₖ taggedValue readers dim mat tag' g ℓ.2).submatrix
        (appendEquiv dim v v') (appendEquiv dim u u') * recWordProj Pk (u ++ u') =
        (taggedValue readers dim mat tag f ℓ.1 ⊗ₖ taggedValue readers dim mat tag g ℓ.2).submatrix
          (appendEquiv dim v v') (appendEquiv dim u u') * recWordProj Pk (u ++ u') ∧
      (taggedValue readers dim mat tag f ℓ.1 ⊗ₖ taggedValue readers dim mat tag g ℓ.2).submatrix
          (appendEquiv dim v v') (appendEquiv dim u u') * recWordProj Pk (u ++ u') =
        recWordProj Pk (v ++ v') *
          (taggedValue readers dim mat tag f ℓ.1 ⊗ₖ taggedValue readers dim mat tag g ℓ.2).submatrix
            (appendEquiv dim v v') (appendEquiv dim u u') * recWordProj Pk (u ++ u')
    rw [recWordProj_append Pk u u', recWordProj_append Pk v v', Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hf1, hg1, hf2, hg2]
    exact ⟨rfl, rfl⟩

/-- **On a closed expression the values at the two families of tags agree.** -/
theorem taggedValue_closed_wordProj (hP : ∀ a, Pk a * Pk a = Pk a)
    (htag : ∀ a i, tag' a i * Pk a = tag a i * Pk a) (htagP : ∀ a i, tag a i * Pk a = Pk a * tag a i * Pk a)
    (e : Expr S [] [])
    (h : CouponsIn (fun k => mat k * recWordProj Pk (S.input k) =
      recWordProj Pk (S.output k) * mat k * recWordProj Pk (S.input k)) e) (ℓ : Tags readers e) :
    taggedValue readers dim mat tag' e ℓ = taggedValue readers dim mat tag e ℓ := by
  have := (taggedValue_wordProj Pk readers mat tag tag' hP htag htagP e h ℓ).1
  simpa [recWordProj] using this

end WordProj

namespace Ribbon

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι)

/-! ## The tables -/

section Tables

open Classical in
/-- **The coupon maps**: the given map at a coupon satisfying `P`, zero at the others. -/
def couponGen (P : Fin T.signature.coupons → Prop)
    (gR : ∀ c, P c → Mat F.dim (ofList (someL σ') (T.signature.input c)) (ofList (someL σ') (T.signature.output c)))
    (hgR : ∀ c h, gR c h ∈ F.homSpan _ _) (k : Fin T.signature.coupons) :
    F.homSpan (ofList (someL σ') (T.signature.input k)) (ofList (someL σ') (T.signature.output k)) :=
  if h : P k then ⟨gR k h, hgR k h⟩ else 0

/-- **The coupon matrices of the record tables** (Lemma 17.27): the fibre of the map of a coupon on the total fibres of
its words, in Kronecker coordinates, scaled by `sc`. -/
def recMat (gC : ∀ k : Fin T.signature.coupons,
      F.homSpan (ofList (someL σ') (T.signature.input k)) (ofList (someL σ') (T.signature.output k)))
    (sc : Fin T.signature.coupons → ℂ) (k : Fin T.signature.coupons) :
    Matrix (WordIdx (pdim Φ (someL σ')) (T.signature.output k)) (WordIdx (pdim Φ (someL σ')) (T.signature.input k))
      ℂ :=
  sc k • (kron Φ (someL σ') (T.signature.output k) * BD (fun a c => Φ.map (gC k) a c) *
    (kron Φ (someL σ') (T.signature.input k))ᴴ)

/-- **The tag matrices of the record tables** (Lemma 17.27): the reader family of a letter at a tag, on the word of the
letter followed by the empty word, read on the coordinates of the total fibre of the letter. -/
def recTag {D : ℕ}
    (R : ∀ x : Fin T.letters, Fin D → ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)
    (x : Fin T.letters) (t : Fin D) : Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ :=
  readerKron Φ (someL σ') x fun b c => listEndFib Φ b c (R x t b c)

variable {D : ℕ}

/-- **The tag matrices read through the letter columns**: `Σ_{b,c} C_{bc} R_t(b,c) C_{bc}*`. -/
theorem recTag_eq
    (R : ∀ x : Fin T.letters, Fin D → ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)
    (x : Fin T.letters) (t : Fin D) :
    recTag Φ σ' R x t =
      ∑ b : J₀, ∑ c : J₀, letterCol Φ (someL σ') x b c * R x t b c * (letterCol Φ (someL σ') x b c)ᴴ := by
  ext s s'
  simp only [recTag, readerKron, kronTot, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    kronAt_listEndFib Φ (someL σ') x b c (R x t b c) s s'

/-- **The tags resolve the identity** when the reader families do at every pair of labels. -/
theorem recTag_complete
    (R : ∀ x : Fin T.letters, Fin D → ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)
    (hR : ∀ x b c, ∑ t, R x t b c = 1) (x : Fin T.letters) : ∑ t, recTag Φ σ' R x t = 1 := by
  simp only [recTag_eq]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (sum_letterCol_mul_conjTranspose Φ (someL σ') x)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hR x b c, Matrix.mul_one]

/-- **The tags with the remaining part of a larger word**: the reader families resolve a projection
`P` of the word of the letter, and the complement `1 - P` is added to the tag `t₀`. -/
def recTagA (R : ∀ x : Fin T.letters, Fin D → ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)
    (P : ∀ x : Fin T.letters, ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ) (t₀ : Fin D) :
    ∀ x : Fin T.letters, Fin D → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ :=
  recTag Φ σ' fun x t b c => R x t b c + if t = t₀ then 1 - P x b c else 0

/-- **The tags with the remaining part resolve the identity** when the reader families resolve `P`. -/
theorem recTagA_complete
    (R : ∀ x : Fin T.letters, Fin D → ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)
    (P : ∀ x : Fin T.letters, ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ) (t₀ : Fin D)
    (hR : ∀ x b c, ∑ t, R x t b c = P x b c) (x : Fin T.letters) : ∑ t, recTagA Φ σ' R P t₀ x t = 1 :=
  recTag_complete Φ σ' _ (fun x b c => by simp [Finset.sum_add_distrib, hR x b c]) x

/-- **The Kronecker projection of a letter**: the projection family on the word of the letter followed by the empty
word, read on the coordinates of the total fibre of the letter. -/
def recProj (P : ∀ x : Fin T.letters, ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ) (x : Fin T.letters) :
    Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ :=
  readerKron Φ (someL σ') x fun b c => listEndFib Φ b c (P x b c)

variable (R : ∀ x : Fin T.letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)
  (P : ∀ x : Fin T.letters, ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)

/-- The record projections are idempotent when the fibre projections are. -/
theorem recProj_idem (hP : ∀ x b c, P x b c * P x b c = P x b c) (x : Fin T.letters) :
    recProj Φ σ' P x * recProj Φ σ' P x = recProj Φ σ' P x := by
  simp only [recProj, readerKron_mul, ← listEndFib_mul, hP]

/-- **The tags with the remaining part agree with the tags on the projections.** -/
theorem recTagA_mul_recProj (t₀ : Fin D) (hP : ∀ x b c, P x b c * P x b c = P x b c) (x : Fin T.letters)
    (t : Fin D) : recTagA Φ σ' R P t₀ x t * recProj Φ σ' P x = recTag Φ σ' R x t * recProj Φ σ' P x := by
  simp only [recTagA, recTag, recProj, readerKron_mul, ← listEndFib_mul]
  congr 1
  funext b c
  congr 1
  split_ifs
  · rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hP, sub_self, add_zero]
  · rw [add_zero]

/-- **The tags map the projections into themselves** when the reader families are absorbed by the projections on both
sides. -/
theorem recTag_mul_recProj (hRP : ∀ x t b c, R x t b c * P x b c = R x t b c ∧ P x b c * R x t b c = R x t b c)
    (x : Fin T.letters) (t : Fin D) :
    recTag Φ σ' R x t * recProj Φ σ' P x = recProj Φ σ' P x * recTag Φ σ' R x t * recProj Φ σ' P x := by
  simp only [recTag, recProj, readerKron_mul, ← listEndFib_mul]
  congr 1
  funext b c
  rw [(hRP x t b c).2, (hRP x t b c).1]

end Tables

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
