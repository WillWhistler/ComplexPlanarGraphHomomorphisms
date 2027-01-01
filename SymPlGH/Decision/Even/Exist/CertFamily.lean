module

public import SymPlGH.Decision.Even.Exist.NativeE
public import SymPlGH.Decision.Even.Exist.NativeClass
public import SymPlGH.Decision.Even.Exist.WholeLetters
public import SymPlGH.Decision.Even.Exist.PieceLayout

/-!
# The native objects of the letters of an even certificate

Section 42 (the letters of the certificate: the names, then the oriented table letters) and Theorem 42.2 (the
native category, with native unitary decompositions read in fixed orthonormal charts). The remainder `r` of a
certificate is the range of an isometry into the assignments of an old word `host r`, read on index lists
(`RemData`): a whole letter is its whole word with its coordinates, a name is the range of its minimal projection
with an orthonormal basis. With objects for the physical kinds this is a family of native objects (`RemData.family`),
whose native class is the class of the certificate.

A word of remainders includes isometrically into the old word of its hosts (`RemData.wincl`, native). Hence a native
map between the expansions of two words of whole letters, read at the expanded coordinates, is a member of the native
class between the two words of remainders (`RemData.mem_nc_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

/-- **The native objects of the physical kinds**, with flat coordinates of their sizes. -/
structure KindObjs {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) where
  obj : ℕ → NativeObject R
  sz : ℕ → ℕ
  eqv : ∀ k, (obj k).X ≃ Fin (sz k)

/-- The letters of the remainders `rs` (the remainder `r` has the code `r + 1`). -/
def remLtrs (rs : List ℕ) : List ELtr := rs.map fun r => ELtr.rem (r + 1)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C)

/-- The inclusion of a remainder into the assignments of its host word, read on index lists. -/
def remIncl (host : ℕ → Word) (sz : ℕ → ℕ) (vec : ℕ → List ℕ → ℕ → ℂ) (r : ℕ) :
    Matrix (WordAssign E.dim (host r)) (Fin (sz r)) ℂ :=
  Matrix.of fun t j => vec r (WordAssign.toList (host r) t) j.val

/-- **The remainders of an even certificate as ranges in old words** (Section 42 and Theorem 42.2): the remainder `r` is
the range of
the isometry with columns `vec r · j` in the assignments of its host word, with a native range projection. -/
structure RemData where
  host : ℕ → Word
  sz : ℕ → ℕ
  vec : ℕ → List ℕ → ℕ → ℂ
  iso : ∀ r, (remIncl E host sz vec r)ᴴ * remIncl E host sz vec r = 1
  proj : ∀ r, remIncl E host sz vec r * (remIncl E host sz vec r)ᴴ ∈
    (OldTable.flatObj E (host r)).Hom (OldTable.flatObj E (host r))

namespace RemData

variable {E} (Q : RemData E)

/-- The inclusion of a remainder into its host word. -/
def incl (r : ℕ) : Matrix (WordAssign E.dim (Q.host r)) (Fin (Q.sz r)) ℂ := remIncl E Q.host Q.sz Q.vec r

/-- **The native object of a remainder**: the range of its inclusion. -/
def obj (r : ℕ) : NativeObject D.residuePalette :=
  (OldTable.flatObj E (Q.host r)).ofRange (Q.incl r) (Q.iso r) (Q.proj r)

/-- The inclusion of the `r`-th object into its host lies among the maps of the family. -/
theorem incl_mem (r : ℕ) : Q.incl r ∈ (Q.obj r).Hom (OldTable.flatObj E (Q.host r)) := ofRange_incl_mem

/-- **The family of native objects of an even certificate**: the kinds and the remainders. -/
def family (K : KindObjs D.residuePalette) : LetterFamily D.residuePalette where
  kind := K.obj
  rem := Q.obj
  kindSz := K.sz
  remSz := Q.sz
  kindEqv := K.eqv
  remEqv := fun _ => Equiv.refl _

variable (K : KindObjs D.residuePalette)

/-- The host word of a word of remainders. -/
def hostW : List ℕ → Word
  | [] => []
  | r :: rs => Q.host r ++ hostW rs

/-- **The inclusion of a word of remainders into the old word of its hosts.** -/
def wincl : (rs : List ℕ) → Matrix (WordAssign E.dim (Q.hostW rs)) (wordObj (Q.family K).obj (remLtrs rs)).X ℂ
  | [] => Matrix.of fun _ _ => 1
  | r :: rs => flatJoin E (Q.host r) (Q.hostW rs) * (Q.incl r ⊗ₖ wincl rs)

/-- **The inclusion of a word of remainders is native.** -/
theorem wincl_mem (Mi : MirrorData D.residuePalette) : ∀ rs : List ℕ,
    Q.wincl K rs ∈ (wordObj (Q.family K).obj (remLtrs rs)).Hom (OldTable.flatObj E (Q.hostW rs))
  | [] => flatUnit_mem E
  | r :: rs => comp_mem (tensor_mem (Q.incl_mem r) (wincl_mem Mi rs)) (flatJoin_mem E Mi (Q.host r) (Q.hostW rs))

/-- The coordinates of a point of a word of remainders. -/
def tupleList : (rs : List ℕ) → (wordObj (Q.family K).obj (remLtrs rs)).X → List ℕ
  | [], _ => []
  | _ :: rs, (j, x) => j.val :: tupleList rs x

/-- The tuple list of a coordinate of the word of remainders has entries below the listed sizes. -/
theorem tupleList_valid : ∀ (rs : List ℕ) (x : (wordObj (Q.family K).obj (remLtrs rs)).X),
    List.Forall₂ (fun d a => a < d) (rs.map Q.sz) (Q.tupleList K rs x)
  | [], _ => List.Forall₂.nil
  | _ :: rs, (j, x) => List.Forall₂.cons j.isLt (tupleList_valid rs x)

/-- Every list of entries below the listed sizes is the tuple list of some coordinate. -/
theorem exists_tuple : ∀ (rs : List ℕ) (ys : List ℕ), List.Forall₂ (fun d a => a < d) (rs.map Q.sz) ys →
    ∃ x : (wordObj (Q.family K).obj (remLtrs rs)).X, Q.tupleList K rs x = ys
  | [], [], _ => ⟨(), rfl⟩
  | r :: rs, y :: ys, List.Forall₂.cons h rest => by
    obtain ⟨x, hx⟩ := exists_tuple rs ys rest
    exact ⟨((⟨y, h⟩ : Fin (Q.sz r)), x), by simp only [tupleList, hx]⟩

/-- The size of the remainder letters of a list is the product of their sizes. -/
theorem eszL_remLtrs (rs : List ℕ) : eszL (Q.family K).sz (remLtrs rs) = (rs.map Q.sz).prod := by
  simp only [eszL, remLtrs, List.map_map]
  rfl

/-- The flat index of a point of the word object of remainder letters is the flat index of its
    tuple. -/
theorem wordEqv_tuple : ∀ (rs : List ℕ) (x : (wordObj (Q.family K).obj (remLtrs rs)).X),
    (((Q.family K).wordEqv (remLtrs rs) x : Fin _) : ℕ) = flatOf (rs.map Q.sz) (Q.tupleList K rs x)
  | [], x => (Q.family K).wordEqv_nil x
  | r :: rs, (j, x) => by
    have h := (Q.family K).wordEqv_cons (ELtr.rem (r + 1)) (remLtrs rs) j x
    have ih := wordEqv_tuple rs x
    have hs := Q.eszL_remLtrs K rs
    change (((Q.family K).wordEqv (ELtr.rem (r + 1) :: remLtrs rs) (j, x) : Fin _) : ℕ) =
      j.val * (rs.map Q.sz).prod + flatOf (rs.map Q.sz) (Q.tupleList K rs x)
    rw [h, ih, hs]
    rfl

/-- **The flat read at the coordinates of points.** -/
theorem flat_tuple {rs rs' : List ℕ}
    (g : Matrix (wordObj (Q.family K).obj (remLtrs rs')).X (wordObj (Q.family K).obj (remLtrs rs)).X ℂ)
    (y : (wordObj (Q.family K).obj (remLtrs rs')).X) (x : (wordObj (Q.family K).obj (remLtrs rs)).X) :
    (Q.family K).flat (remLtrs rs) (remLtrs rs') g (flatOf (rs'.map Q.sz) (Q.tupleList K rs' y))
      (flatOf (rs.map Q.sz) (Q.tupleList K rs x)) = g y x := by
  rw [← Q.wordEqv_tuple K rs' y, ← Q.wordEqv_tuple K rs x]
  exact (Q.family K).flat_apply g y x

/-- **A native map between the host words of two words of remainders gives a member of the native class.** -/
theorem mem_nc_of_hosts (Mi : MirrorData D.residuePalette) {rs rs' : List ℕ} {f : List ℕ → List ℕ → ℂ}
    (hf : NativeE E (Q.hostW rs) (Q.hostW rs') f) :
    (Q.family K).flat (remLtrs rs) (remLtrs rs') ((Q.wincl K rs')ᴴ * (eMat E (Q.hostW rs) (Q.hostW rs') f * Q.wincl K rs))
      ∈ ((Q.family K).nc Mi).N (remLtrs rs) (remLtrs rs') :=
  ⟨_, comp_mem (comp_mem (Q.wincl_mem K Mi rs) hf) (adjoint_mem Mi (Q.wincl_mem K Mi rs')), rfl⟩

/-- The entries of the inclusion of a word of remainders, on index lists. -/
def winclL : List ℕ → List ℕ → List ℕ → ℂ
  | [], _, _ => 1
  | r :: rs, l, j :: c => Q.vec r (l.take (Q.host r).length) j * winclL rs (l.drop (Q.host r).length) c
  | _ :: _, _, [] => 0

/-- **The entries of the inclusion of a word of remainders** are the products of the columns of the remainders on
the consecutive pieces of the index list of the host word. -/
theorem wincl_apply : ∀ (rs : List ℕ) (t : WordAssign E.dim (Q.hostW rs))
    (x : (wordObj (Q.family K).obj (remLtrs rs)).X),
    Q.wincl K rs t x = Q.winclL rs (WordAssign.toList (Q.hostW rs) t) (Q.tupleList K rs x) := by
  intro rs
  induction rs with
  | nil => intro t x; rfl
  | cons r rs ih =>
    show ∀ (t : WordAssign E.dim (Q.host r ++ Q.hostW rs))
      (x : Fin (Q.sz r) × (wordObj (Q.family K).obj (remLtrs rs)).X),
      (flatJoin E (Q.host r) (Q.hostW rs) * (Q.incl r ⊗ₖ Q.wincl K rs)) t x =
        Q.winclL (r :: rs) (WordAssign.toList (Q.host r ++ Q.hostW rs) t) (x.1.val :: Q.tupleList K rs x.2)
    intro t x
    rw [Matrix.mul_apply, Fintype.sum_eq_single (assignAppend _ _ t)
      (fun p hp => by rw [flatJoin_apply, ite_eq_right (fun e => hp e.symm), zero_mul]), flatJoin_apply,
      ite_eq_left rfl, one_mul, Matrix.kroneckerMap_apply, ih]
    have hl : (WordAssign.toList (Q.host r) (assignAppend (Q.host r) (Q.hostW rs) t).1).length = (Q.host r).length :=
      WordAssign.length_toList _ _
    simp only [winclL, toList_assignAppend (Q.host r) (Q.hostW rs) t, List.take_left' hl, List.drop_left' hl, incl,
      remIncl, Matrix.of_apply]

/-- The tuple list of a coordinate has one entry per remainder. -/
theorem length_tupleList : ∀ (rs : List ℕ) (x : (wordObj (Q.family K).obj (remLtrs rs)).X),
    (Q.tupleList K rs x).length = rs.length
  | [], _ => rfl
  | _ :: rs, (_, x) => by simp only [tupleList, List.length_cons, length_tupleList rs x]

end RemData

/-! ### Whole letters -/

variable {E} in
/-- **The whole letters among the remainders** (Section 42): the remainder `pieceRem nN a` of an
oriented whole letter `a`
is its whole word, with the coordinates of the whole letter. -/
structure RemData.Letters (Q : RemData E) (wl : ℕ → Word) (nN n : ℕ) : Prop where
  host : ∀ x < n, ∀ b, Q.host (pieceRem nN (x, b)) = wholeWord wl (x, b)
  sz : ∀ x < n, ∀ b, Q.sz (pieceRem nN (x, b)) = wholeDim E.dim wl x
  vec : ∀ x < n, ∀ b, ∀ l j, Q.vec (pieceRem nN (x, b)) l j = if l = wholeIdx E.dim wl (x, b) j then 1 else 0

namespace RemData

variable {E} (Q : RemData E) (K : KindObjs D.residuePalette) {wl : ℕ → Word} {nN n : ℕ}

/-- Under the letter facts, the host word of the remainders of a word of letters is its expanded
    word. -/
theorem hostW_letters (hQ : Q.Letters wl nN n) : ∀ W : Word, (∀ a ∈ W, a.1 < n) →
    Q.hostW (W.map (pieceRem nN)) = expandW wl W
  | [], _ => rfl
  | a :: W, h => by
    change Q.host (pieceRem nN a) ++ Q.hostW (W.map (pieceRem nN)) = wholeWord wl a ++ expandW wl W
    rw [hostW_letters hQ W fun b hb => h b (List.mem_cons_of_mem a hb)]
    obtain ⟨x, b⟩ := a
    rw [hQ.host x (h _ List.mem_cons_self) b]

/-- Under the letter facts, the sizes of the remainders of a word of letters are its whole
    dimensions. -/
theorem sz_letters (hQ : Q.Letters wl nN n) : ∀ W : Word, (∀ a ∈ W, a.1 < n) →
    (W.map (pieceRem nN)).map Q.sz = dimsOf (wholeDim E.dim wl) W
  | [], _ => rfl
  | a :: W, h => by
    obtain ⟨x, b⟩ := a
    simp only [List.map_cons, dimsOf] at *
    rw [hQ.sz x (h _ List.mem_cons_self) b, sz_letters hQ W fun c hc => h c (List.mem_cons_of_mem _ hc)]
    rfl

/-- **The entries of the inclusion of a word of whole letters** read the expanded coordinates. -/
theorem winclL_letters (hQ : Q.Letters wl nN n) : ∀ (W : Word), (∀ a ∈ W, a.1 < n) → ∀ (l c : List ℕ),
    l.length = (expandW wl W).length → c.length = W.length →
    Q.winclL (W.map (pieceRem nN)) l c = if l = expandI E.dim wl W c then 1 else 0
  | [], _, l, c, hl, _ => by
    have h0 : l = [] := List.eq_nil_of_length_eq_zero hl
    subst h0
    simp [winclL, expandI]
  | _ :: _, _, _, [], _, hc => absurd hc (by simp)
  | (y, b) :: W, h, l, j :: c, hl, hc => by
    have hy := h _ List.mem_cons_self
    have ih := winclL_letters hQ W (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hlen : (wholeIdx E.dim wl (y, b) j).length = (wholeWord wl (y, b)).length := length_wholeIdx _ _
    show Q.vec (pieceRem nN (y, b)) (l.take (Q.host (pieceRem nN (y, b))).length) j *
        Q.winclL (W.map (pieceRem nN)) (l.drop (Q.host (pieceRem nN (y, b))).length) c =
      if l = wholeIdx E.dim wl (y, b) j ++ expandI E.dim wl W c then 1 else 0
    rw [hQ.host y hy b, hQ.vec y hy b, ih (l.drop (wholeWord wl (y, b)).length) c
      (by simp only [expandW, List.length_append, List.length_drop] at hl ⊢; omega)
      (by simpa using hc)]
    by_cases h₁ : l.take (wholeWord wl (y, b)).length = wholeIdx E.dim wl (y, b) j
    · by_cases h₂ : l.drop (wholeWord wl (y, b)).length = expandI E.dim wl W c
      · rw [ite_eq_left h₁, ite_eq_left h₂, one_mul, ite_eq_left]
        rw [← List.take_append_drop (wholeWord wl (y, b)).length l, h₁, h₂]
      · rw [ite_eq_right h₂, mul_zero, ite_eq_right]
        intro e
        apply h₂
        rw [e, List.drop_left' hlen]
    · rw [ite_eq_right h₁, zero_mul, ite_eq_right]
      intro e
      apply h₁
      rw [e, List.take_left' hlen]

/-- Summing `g` over the assignments of `V` restricted to the one with list `l` gives `g` at that
    assignment. -/
theorem sum_toList_ite {V : Word} {l : List ℕ} (hl : Valid E.dim V l) (g : List ℕ → ℂ) :
    ∑ t : WordAssign E.dim V, (if WordAssign.toList V t = l then (1 : ℂ) else 0) * g (WordAssign.toList V t) = g l := by
  obtain ⟨t₀, rfl⟩ := exists_wordAssign_of_valid hl
  rw [Fintype.sum_eq_single t₀ (fun t ht => by
    rw [ite_eq_right (fun e => ht (WordAssign.toList_injective V e)), zero_mul]), ite_eq_left rfl, one_mul]

/-- **A native map between the expansions of two words of whole letters, read at the expanded coordinates, is a
member of the native class of the certificate** between the two words of remainders. -/
theorem mem_nc_letters (Mi : MirrorData D.residuePalette) (hQ : Q.Letters wl nN n) {W W' : Word}
    (hW : ∀ a ∈ W, a.1 < n) (hW' : ∀ a ∈ W', a.1 < n) {f : List ℕ → List ℕ → ℂ}
    (hf : NativeE E (expandW wl W) (expandW wl W') f) {M : FM}
    (hbox : Boxed (dimsOf (wholeDim E.dim wl) W').prod (dimsOf (wholeDim E.dim wl) W).prod M)
    (hM : ∀ ys xs, Valid (wholeDim E.dim wl) W' ys → Valid (wholeDim E.dim wl) W xs →
      M (flatOf (dimsOf (wholeDim E.dim wl) W') ys) (flatOf (dimsOf (wholeDim E.dim wl) W) xs) =
        f (expandI E.dim wl W' ys) (expandI E.dim wl W xs)) :
    M ∈ ((Q.family K).nc Mi).N (remLtrs (W.map (pieceRem nN))) (remLtrs (W'.map (pieceRem nN))) := by
  have hh := Q.hostW_letters hQ W hW
  have hh' := Q.hostW_letters hQ W' hW'
  have hf' : NativeE E (Q.hostW (W.map (pieceRem nN))) (Q.hostW (W'.map (pieceRem nN))) f := by
    rw [hh, hh']; exact hf
  have hmem := Q.mem_nc_of_hosts K Mi hf'
  have hsz := Q.sz_letters hQ W hW
  have hsz' := Q.sz_letters hQ W' hW'
  convert hmem using 1
  funext i k
  by_cases hik : i < (dimsOf (wholeDim E.dim wl) W').prod ∧ k < (dimsOf (wholeDim E.dim wl) W).prod
  · obtain ⟨hi, hk⟩ := hik
    have vi := unflat_valid _ _ hi
    have vk := unflat_valid _ _ hk
    obtain ⟨y, hy⟩ := Q.exists_tuple K (W'.map (pieceRem nN)) _ (hsz' ▸ vi)
    obtain ⟨x, hx⟩ := Q.exists_tuple K (W.map (pieceRem nN)) _ (hsz ▸ vk)
    have ei : i = flatOf ((W'.map (pieceRem nN)).map Q.sz) (Q.tupleList K _ y) := by
      rw [hy, hsz', flatOf_unflat _ _ hi]
    have ek : k = flatOf ((W.map (pieceRem nN)).map Q.sz) (Q.tupleList K _ x) := by
      rw [hx, hsz, flatOf_unflat _ _ hk]
    have vX : Valid (wholeDim E.dim wl) W (Q.tupleList K _ x) := valid_of_forall₂ (hsz ▸ Q.tupleList_valid K _ x)
    have vY : Valid (wholeDim E.dim wl) W' (Q.tupleList K _ y) := valid_of_forall₂ (hsz' ▸ Q.tupleList_valid K _ y)
    rw [ei, ek, Q.flat_tuple K, hsz', hsz, hM _ _ vY vX]
    have vx : Valid E.dim (Q.hostW (W.map (pieceRem nN))) (expandI E.dim wl W (Q.tupleList K _ x)) := by
      rw [hh]; exact valid_expandI vX
    have vy : Valid E.dim (Q.hostW (W'.map (pieceRem nN))) (expandI E.dim wl W' (Q.tupleList K _ y)) := by
      rw [hh']; exact valid_expandI vY
    have lx : (Q.tupleList K _ x).length = W.length := by rw [Q.length_tupleList, List.length_map]
    have ly : (Q.tupleList K _ y).length = W'.length := by rw [Q.length_tupleList, List.length_map]
    have inner : ∀ t' : WordAssign E.dim (Q.hostW (W'.map (pieceRem nN))),
        ∑ t : WordAssign E.dim (Q.hostW (W.map (pieceRem nN))),
          eMat E (Q.hostW (W.map (pieceRem nN))) (Q.hostW (W'.map (pieceRem nN))) f t' t *
            Q.wincl K (W.map (pieceRem nN)) t x =
          f (WordAssign.toList _ t') (expandI E.dim wl W (Q.tupleList K _ x)) := by
      intro t'
      refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (sum_toList_ite vx (fun l => f (WordAssign.toList _ t') l))
      rw [Q.wincl_apply K, Q.winclL_letters hQ W hW _ _ (by rw [WordAssign.length_toList, hh]) lx, mul_comm]
      rfl
    have outer : ∑ t' : WordAssign E.dim (Q.hostW (W'.map (pieceRem nN))),
        star (Q.wincl K (W'.map (pieceRem nN)) t' y) *
          f (WordAssign.toList _ t') (expandI E.dim wl W (Q.tupleList K _ x)) =
        f (expandI E.dim wl W' (Q.tupleList K _ y)) (expandI E.dim wl W (Q.tupleList K _ x)) := by
      refine Eq.trans (Finset.sum_congr rfl fun t' _ => ?_)
        (sum_toList_ite vy (fun l => f l (expandI E.dim wl W (Q.tupleList K _ x))))
      rw [Q.wincl_apply K, Q.winclL_letters hQ W' hW' _ _ (by rw [WordAssign.length_toList, hh']) ly]
      split_ifs <;> simp
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, inner]
    exact outer.symm
  · rw [hbox i k (fun h => hik h)]
    simp only [LetterFamily.flat, Q.eszL_remLtrs K, hsz, hsz']
    rw [dite_eq_right hik]

end RemData

end SymPlGH.Decision.Even.Exist
