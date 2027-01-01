module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotTies
public import SymPlGH.Even.Record.ActionReaderRight

/-!
# The readers of the fused letters from natural readers of the pair carriers

Lemma 15.17 (the action of a point λ of the opened `J` at `(i, j)` is the orthogonal projection of `Y_(ij)`, and the
projections of the distinct points sum to `I`), Lemma 13.19 (a reader that is a natural dagger action of a code splits
a strand into orthogonal bimodule projections), Lemma 13.23.

The pair word of a fused letter (`chargedPair`) carries the tensor of the carriers of its two letters (`pairCarrier`).
A natural reader of the pair carrier by a code, its projections read in the record field, gives the readers of the
fused letters (`ChargedInputData.extendedReadersOf`): the projections, their laws and the completeness of the slots are
those of the reader; the readers in the record field are the values of the opened readers; and the right linearity of
the opened readers for the right action of the fused letter (`ChargedInputData.readerLOf_right`) is the right
linearity of the opened readers of a natural action (`openedActionReader_right`) for the reader read on the coordinates
of the fused letter (`CodeFamily.Reader.ofEquiv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open SymPlGH.Evaluation.Odd.Record.ExpansionTable (pairDeg pairDegV)

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y Y' : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- **A reader of a carrier read on new coordinates.** -/
def Reader.ofEquiv (e : Y' ≃ Y) {P : F.Carrier Y} {s : σ} (ρ : F.Reader P s) : F.Reader (P.ofEquiv e) s where
  proj x := (ρ.proj x).submatrix e e
  herm x := (ρ.herm x).submatrix e
  orth x x' := by
    rw [Matrix.submatrix_mul_equiv, ρ.orth]
    split_ifs <;> simp
  sum := by
    have h := congrArg (fun M : Matrix Y Y ℂ => M.submatrix e e) ρ.sum
    simp only [Matrix.submatrix_one_equiv] at h
    rw [← h]
    ext u v
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  natural t a c x := by
    show (passageBlock (P.pass t) a c).submatrix e e * (ρ.proj x).submatrix e e =
      ∑ b, ∑ x', passageBlock (F.cross t s) b c x' x •
        ((ρ.proj x').submatrix e e * (passageBlock (P.pass t) a b).submatrix e e)
    rw [Matrix.submatrix_mul_equiv, ρ.natural t a c x]
    simp only [Matrix.submatrix_mul_equiv]
    ext u v
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Even.Record

open Matrix
/-- **The opened reader of a reader read on new coordinates** is the opened reader read on them. -/
theorem actionReader_submatrix {G Y Y' X : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] [Fintype X] (m : Matrix G (G × G) ℂ) (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ) (e : Y' ≃ Y) :
    actionReader m h (fun x => (ρ x).submatrix e e) =
      (actionReader m h ρ).submatrix ((Equiv.refl G).prodCongr e) ((Equiv.refl G).prodCongr e) := by
  ext p q
  rw [actionReader_apply, Matrix.submatrix_apply, actionReader_apply]
  rfl


end SymPlGH.Even.Record

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

section Pair

variable (period) in
/-- **The pair word of a fused letter**: the pair `V^v V = l(s, e) l(s, −e)` of its shore, `e = 1` on the shore `true`
and `e = −1` on the shore `false` (the pair of the leg expansion, Lemma 15.17). -/
abbrev chargedPair (j : Fin 2) : List (Fin (Charged.dLetters period)) :=
  [Charged.dletter period (decide (j = 1)) (pairDeg period (decide (j = 1))),
    Charged.dletter period (decide (j = 1)) (pairDegV period (decide (j = 1)))]

variable (period) in
/-- **The carrier of the pair word of a fused letter**: the tensor of the carriers of its two letters. -/
abbrev pairCarrier {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (V W : ℕ → F.Carrier (Fin qP))
    (j : Fin 2) : F.Carrier (WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) :=
  (chargedDCarrier period V W (Charged.dletter period (decide (j = 1)) (pairDeg period (decide (j = 1))))).tensor
    ((chargedDCarrier period V W (Charged.dletter period (decide (j = 1)) (pairDegV period (decide (j = 1))))).tensor
      (CodeFamily.Carrier.unitC F))

end Pair

/-- **A ring homomorphism maps the tensor with the identity to the tensor with the identity.** -/
theorem map_kronecker_one {α β : Type} [Semiring α] [Semiring β] {m n G : Type} [DecidableEq G] (f : α →+* β)
    (M : Matrix m n α) : (M ⊗ₖ (1 : Matrix G G α)).map f = M.map f ⊗ₖ (1 : Matrix G G β) := by
  ext ⟨i, g⟩ ⟨j, g'⟩
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, map_mul]
  split_ifs <;> simp

section Words

variable {n : ℕ} {dim : Fin n → ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {K : Type} [CommRing K]

/-- **A ring homomorphism maps the cable of passages through a word entrywise.** -/
theorem wordC_map (φ : K →+* ℂ) (c : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) K) :
    ∀ (w : List (Fin n)) (p : WordIdx dim w × Λ) (q : Λ × WordIdx dim w),
      φ (wordC c w p q) = wordC (fun a => (c a).map φ) w p q
  | [], p, q => by
    simp only [wordC, Matrix.of_apply]
    split_ifs <;> simp
  | a :: w, p, q => by
    simp only [wordC, Matrix.of_apply, map_sum, map_mul, Matrix.map_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [wordC_map φ c w]

end Words

namespace ResolvedChargedData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- **The passage of the frame through the pair word of a fused letter** (Lemma 13.19; crossings extend to words by
cabling): the cable of the passages through its two letters. -/
abbrev pairPass (a : Fin 2) :
    Matrix (WordIdx X.base.letterDim (X.pairOf a) × Fin k) (Fin k × WordIdx X.base.letterDim (X.pairOf a)) ℂ :=
  wordC (fun b => Lt.pass (Charged.chargeOf period b)) (X.pairOf a)

/-- **The passage of the fused datum through a fused letter is the passage of the frame through its pair word**,
read on the coordinates of the fused letter. -/
theorem fused_passage_emb (srt : Fin 2 → σ) (reader : ∀ j, Fin (X.base.slots (srt j)) →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K)
    (a : Fin 2) (y'' : Fin ((X.fused srt reader).letterDim a)) (r r' : Fin k)
    (y : Fin ((X.fused srt reader).letterDim a)) :
    X.L.complexEmbedding ((X.fused srt reader).passage a (y'', r) (r', y)) =
      X.pairPass a ((X.pairGrouping srt reader).fuseData.coord a y'', r)
        (r', (X.pairGrouping srt reader).fuseData.coord a y) := by
  change X.L.complexEmbedding (wordC X.base.passage (X.pairOf a) ((X.pairGrouping srt reader).fuseData.coord a y'', r)
    (r', (X.pairGrouping srt reader).fuseData.coord a y)) = _
  rw [wordC_map]
  have e : (fun b => (X.base.passage b).map X.L.complexEmbedding) = fun b => Lt.pass (Charged.chargeOf period b) := by
    funext b
    ext p q
    exact X.hf _ (X.complexData.passage_mem b p q)
  rw [e]
  rfl

/-- **The passage of the fused datum through a fused letter is the passage of the frame through its pair word**, read
on the coordinates of the fused letter, for readers on reader systems. -/
theorem fused_passage_embSys (srt : Fin 2 → σ) (rs : (j : Fin 2) → ReaderSystem X.base.slots (srt j))
    (reader : ∀ j, Fin (rs j).n →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K)
    (a : Fin 2) (y'' : Fin ((X.fusedSys srt rs reader).letterDim a)) (r r' : Fin k)
    (y : Fin ((X.fusedSys srt rs reader).letterDim a)) :
    X.L.complexEmbedding ((X.fusedSys srt rs reader).passage a (y'', r) (r', y)) =
      X.pairPass a ((X.pairGroupingSys srt rs reader).fuseData.coord a y'', r)
        (r', (X.pairGroupingSys srt rs reader).fuseData.coord a y) := by
  change X.L.complexEmbedding (wordC X.base.passage (X.pairOf a)
    ((X.pairGroupingSys srt rs reader).fuseData.coord a y'', r)
    (r', (X.pairGroupingSys srt rs reader).fuseData.coord a y)) = _
  rw [wordC_map]
  have e : (fun b => (X.base.passage b).map X.L.complexEmbedding) = fun b => Lt.pass (Charged.chargeOf period b) := by
    funext b
    ext p q
    exact X.hf _ (X.complexData.passage_mem b p q)
  rw [e]
  rfl

section Action

variable (srt : Fin 2 → σ) {Λ : Fin 2 → Type} [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)]
  (img : ∀ j, Fin (X.base.slots (srt j)) → Λ j → Fin X.base.rdim → ℂ)
  (act : ∀ j, Λ j → Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)

/-- **The opened readers of an action are right linear at the pair words** (Lemmas 13.23 and 13.19): for each fused
letter and each slot of its sort, `∑_λ R(img i λ) ⊗ act λ` commutes with the right action of the reference through
the inverse passage of the pair word. -/
def ActionReadersRight : Prop :=
  ∀ a (i : Fin (X.base.slots (srt a))),
    actionReader Fr.mul (img a i) (act a) * rightActThrough Fr.mul (X.pairPass a)ᴴ =
      rightActThrough Fr.mul (X.pairPass a)ᴴ *
        (actionReader Fr.mul (img a i) (act a) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))

variable (hmem : ∀ j (i : Fin (X.base.slots (srt j))) p q,
    X.actionPairReader srt img act j i p q ∈ X.L.complexEmbedding.range)

/-- **The readers of the fused letters in the record field**: the values of the opened readers of an action on the
pair words. -/
def readerLOfAction (j : Fin 2) (i : Fin (X.base.slots (srt j))) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K :=
  fun p q => (RingHom.mem_range.1 (hmem j i p q)).choose

/-- The complex image of the reader over the field built from an action is the action pair reader. -/
theorem readerLOfAction_emb (j : Fin 2) (i : Fin (X.base.slots (srt j))) (p q) :
    X.L.complexEmbedding (X.readerLOfAction srt img act hmem j i p q) =
      X.actionPairReader srt img act j i p q :=
  (RingHom.mem_range.1 (hmem j i p q)).choose_spec

/-- **The readers of the fused letters commute with the right action of their letters** (Lemmas 13.23 and 13.19): the
right linearity of the opened readers at the pair word, read on the coordinates of the fused letter. -/
theorem readerLOfAction_right (hright : X.ActionReadersRight srt img act) (a : Fin 2) (i : Fin (X.base.slots (srt a))) :
    (X.fused srt (X.readerLOfAction srt img act hmem)).reader a i *
        (X.fused srt (X.readerLOfAction srt img act hmem)).rightAct a =
      (X.fused srt (X.readerLOfAction srt img act hmem)).rightAct a *
        ((X.fused srt (X.readerLOfAction srt img act hmem)).reader a i ⊗ₖ 1) := by
  set e := (X.pairGrouping srt (X.readerLOfAction srt img act hmem)).fuseData.coord a
  set σ1 : Fin k × Fin ((X.fused srt (X.readerLOfAction srt img act hmem)).letterDim a) ≃
      Fin k × WordIdx X.base.letterDim (X.pairOf a) := (Equiv.refl (Fin k)).prodCongr e
  have hR : ((X.fused srt (X.readerLOfAction srt img act hmem)).reader a i).map X.L.complexEmbedding =
      (actionReader Fr.mul (img a i) (act a)).submatrix σ1 σ1 := by
    ext p q
    exact X.readerLOfAction_emb srt img act hmem a i (p.1, e p.2) (q.1, e q.2)
  have hA : ((X.fused srt (X.readerLOfAction srt img act hmem)).rightAct a).map X.L.complexEmbedding =
      (rightActThrough Fr.mul (X.pairPass a)ᴴ).submatrix σ1 (σ1.prodCongr (Equiv.refl (Fin k))) := by
    ext p q
    show X.L.complexEmbedding (∑ s, X.base.mul p.1 (q.1.1, s) *
        X.conj ((X.fused srt (X.readerLOfAction srt img act hmem)).passage a (q.1.2, q.2) (s, p.2))) =
      ∑ s, Fr.mul p.1 (q.1.1, s) * starRingEnd ℂ (X.pairPass a (e q.1.2, q.2) (s, e p.2))
    exact (map_sum X.L.complexEmbedding _ _).trans (Finset.sum_congr rfl fun s _ =>
      (map_mul X.L.complexEmbedding _ _).trans (congrArg₂ (· * ·) (X.emb_mul_eq p.1 q.1.1 s)
        ((X.hconj _).trans (congrArg (starRingEnd ℂ)
          (X.fused_passage_emb srt (X.readerLOfAction srt img act hmem) a q.1.2 q.2 s p.2)))))
  have hK := map_kronecker_one X.L.complexEmbedding ((X.fused srt (X.readerLOfAction srt img act hmem)).reader a i)
    (G := (X.fused srt (X.readerLOfAction srt img act hmem)).Reg)
  have hK2 : ((actionReader Fr.mul (img a i) (act a)).submatrix σ1 σ1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      ((actionReader Fr.mul (img a i) (act a)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)).submatrix
        (σ1.prodCongr (Equiv.refl (Fin k))) (σ1.prodCongr (Equiv.refl (Fin k))) := by
    ext ⟨p, g⟩ ⟨q, g'⟩
    rfl
  apply Matrix.map_injective X.L.complexEmbedding.injective
  beta_reduce
  rw [Matrix.map_mul]
  erw [Matrix.map_mul]
  rw [hK, hR, hA]
  exact (Matrix.submatrix_mul_equiv (actionReader Fr.mul (img a i) (act a))
      (rightActThrough Fr.mul (X.pairPass a)ᴴ) σ1 σ1 (σ1.prodCongr (Equiv.refl (Fin k)))).trans
    ((congrArg (fun M => M.submatrix σ1 (σ1.prodCongr (Equiv.refl (Fin k)))) (hright a i)).trans
      ((Matrix.submatrix_mul_equiv (rightActThrough Fr.mul (X.pairPass a)ᴴ)
        ((actionReader Fr.mul (img a i) (act a)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) σ1
        (σ1.prodCongr (Equiv.refl (Fin k))) (σ1.prodCongr (Equiv.refl (Fin k)))).symm.trans
        (congrArg (fun M => (rightActThrough Fr.mul (X.pairPass a)ᴴ).submatrix σ1
          (σ1.prodCongr (Equiv.refl (Fin k))) * M) hK2.symm)))

/-- **The readers of the fused letters from an action on the pair words** (Lemmas 15.17 and 13.19): the coordinates of
the action with their images at the slots and their matrices on the pair words, the opened readers self-adjoint,
orthogonal over the slots, summing to one and moved by the slot action, with the readers in the record field and the
right linearity at the pair words. -/
def extendedReadersOfAction
    (herm : ∀ j i, (X.actionPairReader srt img act j i)ᴴ = X.actionPairReader srt img act j i)
    (orth : ∀ j i i', X.actionPairReader srt img act j i * X.actionPairReader srt img act j i' =
      if i = i' then X.actionPairReader srt img act j i else 0)
    (sum : ∀ j, ∑ i, X.actionPairReader srt img act j i = 1)
    (moves : ∀ (g : X.base.Perms) j i,
      (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) *
          X.actionPairReader srt img act j i =
        X.actionPairReader srt img act j (g (srt j) i) *
          (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)))
    (hright : X.ActionReadersRight srt img act) : X.ExtendedReaders where
  srt := srt
  rs j := ReaderSystem.ofSort X.base.slots (srt j)
  Λ j _ := Λ j
  img j t i := img j (Fin.cast (congrArg X.base.slots (ReaderSystem.ofSort_get X.base.slots (srt j) t)) i)
  act j _ := act j
  herm := herm
  orth := orth
  sum := sum
  moves := moves
  readerL := X.readerLOfAction srt img act hmem
  readerL_emb := X.readerLOfAction_emb srt img act hmem
  right := X.readerLOfAction_right srt img act hmem hright

end Action

variable (srt : Fin 2 → σ) (pts : ∀ j, SortPoints Fr (srt j))
  (ρ : ∀ j, ResolvedReader (pts j) (WordIdx X.base.letterDim (X.pairOf j)))

/-- **The opened readers of the points are right linear at the pair words** (Lemmas 13.23 and 13.19;
`PointReadersRight` at the pair word): for each fused letter and each slot of its sort, `∑ₓ R(h_(i,x)) ⊗ ρₓ`
commutes with the right action of the reference through the inverse passage of the pair word. -/
def PairReadersRight : Prop :=
  X.ActionReadersRight srt (fun j i => (pts j).h i) fun j => (ρ j).proj

variable (hmem : ∀ j (i : Fin (X.base.slots (srt j))) p q,
    X.pairActionReader srt pts (fun j => (ρ j).proj) j i p q ∈ X.L.complexEmbedding.range)
/-- **The readers of the fused letters in the record field**: the values of the opened readers of the points on the
pair words. -/
def readerLOf (j : Fin 2) (i : Fin (X.base.slots (srt j))) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K :=
  X.readerLOfAction srt (fun j i => (pts j).h i) (fun j => (ρ j).proj) hmem j i

/-- The complex image of the reader over the field built from natural readers is the pair action reader of their
projections. -/
theorem readerLOf_emb (j : Fin 2) (i : Fin (X.base.slots (srt j))) (p q) :
    X.L.complexEmbedding (X.readerLOf srt pts ρ hmem j i p q) =
      X.pairActionReader srt pts (fun j => (ρ j).proj) j i p q :=
  X.readerLOfAction_emb srt (fun j i => (pts j).h i) (fun j => (ρ j).proj) hmem j i p q

/-- **The readers of the fused letters commute with the right action of their letters** (Lemmas 13.23 and 13.19): the
right linearity of the opened readers at the pair word, read on the coordinates of the fused letter. -/
theorem readerLOf_right (hright : X.PairReadersRight srt pts ρ) (a : Fin 2) (i : Fin (X.base.slots (srt a))) :
    (X.fused srt (X.readerLOf srt pts ρ hmem)).reader a i * (X.fused srt (X.readerLOf srt pts ρ hmem)).rightAct a =
      (X.fused srt (X.readerLOf srt pts ρ hmem)).rightAct a *
        ((X.fused srt (X.readerLOf srt pts ρ hmem)).reader a i ⊗ₖ 1) :=
  X.readerLOfAction_right srt (fun j i => (pts j).h i) (fun j => (ρ j).proj) hmem hright a i

/-- **The readers of the fused letters from the readers of the points on the pair words** (Lemma 15.17): the
projections of the points of the codes `srt j` on the pairs, with the readers in the record field and the right
linearity at the pair words. -/
def extendedReadersOf (hright : X.PairReadersRight srt pts ρ) : X.ExtendedReaders :=
  ExtendedReaders.ofPoints X srt pts (fun j => (ρ j).proj) (fun j x => (ρ j).herm x) (fun j => (ρ j).orth)
    (fun j => (ρ j).sum) (X.readerLOf srt pts ρ hmem) (X.readerLOf_emb srt pts ρ hmem)
    (X.readerLOf_right srt pts ρ hmem hright)


end ResolvedChargedData

namespace ChargedInputData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (srt : Fin 2 → σ)
  (ρ : ∀ j, F.Reader (pairCarrier period V W j) (srt j))
  (hmem : ∀ j (i : Fin (X.base.slots (srt j))) p q,
    X.pairActionReader srt (fun j => (ρ j).proj) j i p q ∈ X.L.complexEmbedding.range)
/-- **The readers of the fused letters in the record field**: the values of the opened readers of the natural readers
of the pair carriers. -/
def readerLOf (j : Fin 2) (i : Fin (X.base.slots (srt j))) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K :=
  fun p q => (RingHom.mem_range.1 (hmem j i p q)).choose

/-- The complex image of the reader over the field is the pair action reader of the projections. -/
theorem readerLOf_emb (j : Fin 2) (i : Fin (X.base.slots (srt j))) (p q) :
    X.L.complexEmbedding (X.readerLOf srt ρ hmem j i p q) = X.pairActionReader srt (fun j => (ρ j).proj) j i p q :=
  (RingHom.mem_range.1 (hmem j i p q)).choose_spec


/-- **The passage of the fused datum through a fused letter is the compressed passage through its pair carrier**, read
on the coordinates of the fused letter. -/
theorem fused_passage_emb (reader : ∀ j, Fin (X.base.slots (srt j)) →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K)
    (a : Fin 2) (y'' : Fin ((X.fused srt reader).letterDim a)) (r r' : Fin k)
    (y : Fin ((X.fused srt reader).letterDim a)) :
    X.L.complexEmbedding ((X.fused srt reader).passage a (y'', r) (r', y)) =
      F.compPass ((pairCarrier period V W a).ofEquiv ((X.pairGrouping srt reader).fuseData.coord a)) sort R.ι
        (y'', r) (r', y) := by
  have h := wordPassage_tie X.base F R (fun a => chargedDCarrier period V W a)
    X.base_laws (fun a => X.datum_passage_tie a) (X.pairOf a) ((X.pairGrouping srt reader).fuseData.coord a y'') r r'
    ((X.pairGrouping srt reader).fuseData.coord a y)
  rw [wordPassage_c] at h
  exact h.trans (compPass_ofEquiv_apply F ((X.pairGrouping srt reader).fuseData.coord a) _ sort R.ι y'' r r' y).symm

/-- **The readers of the fused letters commute with the right action of their letters** (Lemmas 13.23 and 13.19): the
right linearity of the opened readers of a natural action, for the reader read on the coordinates of the fused
letter. -/
theorem readerLOf_right (a : Fin 2) (i : Fin (X.base.slots (srt a))) :
    (X.fused srt (X.readerLOf srt ρ hmem)).reader a i * (X.fused srt (X.readerLOf srt ρ hmem)).rightAct a =
      (X.fused srt (X.readerLOf srt ρ hmem)).rightAct a * ((X.fused srt (X.readerLOf srt ρ hmem)).reader a i ⊗ₖ 1) := by
  have hR : ((X.fused srt (X.readerLOf srt ρ hmem)).reader a i).map X.L.complexEmbedding =
      actionReader (F.compMulOf sort R.ι) (slotIdem R (srt a) i)
        ((ρ a).ofEquiv ((X.pairGrouping srt (X.readerLOf srt ρ hmem)).fuseData.coord a)).proj := by
    ext p q
    exact (X.readerLOf_emb srt ρ hmem a i (p.1, (X.pairGrouping srt (X.readerLOf srt ρ hmem)).fuseData.coord a p.2)
      (q.1, (X.pairGrouping srt (X.readerLOf srt ρ hmem)).fuseData.coord a q.2)).trans
      (congrFun (congrFun (actionReader_submatrix (F.compMulOf sort R.ι) (slotIdem R (srt a) i) (ρ a).proj
        ((X.pairGrouping srt (X.readerLOf srt ρ hmem)).fuseData.coord a)) p) q).symm
  have hA : ((X.fused srt (X.readerLOf srt ρ hmem)).rightAct a).map X.L.complexEmbedding =
      rightActThrough (F.compMulOf sort R.ι)
        (F.compPass ((pairCarrier period V W a).ofEquiv
          ((X.pairGrouping srt (X.readerLOf srt ρ hmem)).fuseData.coord a)) sort R.ι)ᴴ := by
    ext p q
    show X.L.complexEmbedding (∑ s, X.base.mul p.1 (q.1.1, s) *
        X.conj ((X.fused srt (X.readerLOf srt ρ hmem)).passage a (q.1.2, q.2) (s, p.2))) =
      ∑ s, F.compMulOf sort R.ι p.1 (q.1.1, s) * starRingEnd ℂ (F.compPass ((pairCarrier period V W a).ofEquiv
        ((X.pairGrouping srt (X.readerLOf srt ρ hmem)).fuseData.coord a)) sort R.ι (q.1.2, q.2) (s, p.2))
    exact (map_sum X.L.complexEmbedding _ _).trans (Finset.sum_congr rfl fun s _ =>
      (map_mul X.L.complexEmbedding _ _).trans (congrArg₂ (· * ·) (X.emb_mul_eq p.1 q.1.1 s)
        ((X.hconj _).trans (congrArg (starRingEnd ℂ)
          (X.fused_passage_emb srt (X.readerLOf srt ρ hmem) a q.1.2 q.2 s p.2)))))
  have hK := map_kronecker_one X.L.complexEmbedding ((X.fused srt (X.readerLOf srt ρ hmem)).reader a i)
    (G := (X.fused srt (X.readerLOf srt ρ hmem)).Reg)
  apply Matrix.map_injective X.L.complexEmbedding.injective
  beta_reduce
  rw [Matrix.map_mul]
  erw [Matrix.map_mul]
  rw [hK, hR, hA]
  exact openedActionReader_right R ((ρ a).ofEquiv ((X.pairGrouping srt (X.readerLOf srt ρ hmem)).fuseData.coord a)) i

/-- **The readers of the fused letters from natural readers of the pair carriers** (Lemma 15.17): the projections of
the points of the codes `srt j` on the pairs, with the completeness of the slots and the readers in the record field. -/
def extendedReadersOf (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) : X.ExtendedReaders where
  srt := srt
  Jproj j := (ρ j).proj
  herm j x := (ρ j).herm x
  orth j := (ρ j).orth
  sum j := (ρ j).sum
  full := full
  readerL := X.readerLOf srt ρ hmem
  readerL_emb := X.readerLOf_emb srt ρ hmem
  right := X.readerLOf_right srt ρ hmem

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
