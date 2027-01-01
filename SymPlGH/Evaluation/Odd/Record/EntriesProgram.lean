module

public import SymPlGH.Evaluation.Odd.Record.TokenEntries
public import SymPlGH.Evaluation.Odd.Record.UnaryNestTree

/-!
# The preorder entries of the tree of the fold as a program

See Section 15.

The entries of a token are read from a table of the node codes (`pTemplateU`): for each entry of the token a flag,
the coefficient rows of a leaf and the vector scheme of a join; the values of a leaf come from `leafProgram` at the
pieces of the token and the code of its member (`itemEntryU`), so the entries of a token are those of
`tokEntriesU` (`template_entries`). The member codes are computed by a fold over the piece codes with the table of the
steps of the family (`stepCode`, `memFold`), the member code of a token from the pieces before it; along a word whose
transport is defined these are the codes of the members reached (`memFold_code`). The program of the entries
(`entriesProgramU`) splits the pieces with their class codes by the letters of the tokens and prints the entries of
every token at its member code (`entriesProgramU_run`); read on the flat preorder of a tree these are the entries read
token by token (`progEntriesU_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold
open RecordDatum JoinCore JoinProg DTree
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

namespace VerificationData
open VerShared (VTrack leafVecs)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The member codes -/

section Members

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)

/-- **The code of the member reached by one piece** from the member of code `m`; `M` when the step is not defined or
the codes are out of range. -/
def stepCode (m a : ℕ) : ℕ :=
  if h : m < M ∧ a < V.pieces then ((Fam.trm (eι.symm ⟨m, h.1⟩) [⟨a, h.2⟩]).map fun j => (eι j).val).getD M else M

/-- The step code is at most `M`. -/
theorem stepCode_le (m a : ℕ) : stepCode Fam eι m a ≤ M := by
  unfold stepCode
  split
  · rename_i h
    cases Fam.trm (eι.symm ⟨m, h.1⟩) [⟨a, h.2⟩] with
    | none => exact le_rfl
    | some j => exact (eι j).isLt.le
  · exact le_rfl

/-- The step code at the code of a member is the code of the moved member. -/
theorem stepCode_code (i : Fam.ι) (a : Fin V.pieces) :
    stepCode Fam eι (eι i).val a.val = ((Fam.trm i [a]).map fun j => (eι j).val).getD M := by
  unfold stepCode
  rw [dite_eq_left ⟨(eι i).isLt, a.isLt⟩]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- **The member code reached along a word of piece codes.** -/
def memFold (m : ℕ) (w : List ℕ) : ℕ := w.foldl (fun m a => stepCode Fam eι m a) m

/-- The member fold along the empty word is the start. -/
theorem memFold_nil (m : ℕ) : memFold Fam eι m [] = m := rfl

/-- The member fold along `a :: w` is the fold along `w` from the step code of `a`. -/
theorem memFold_cons (m a : ℕ) (w : List ℕ) : memFold Fam eι m (a :: w) = memFold Fam eι (stepCode Fam eι m a) w :=
  rfl

/-- The member fold along `w₁ ++ w₂` is the fold along `w₂` from the fold along `w₁`. -/
theorem memFold_append (m : ℕ) (w₁ w₂ : List ℕ) :
    memFold Fam eι m (w₁ ++ w₂) = memFold Fam eι (memFold Fam eι m w₁) w₂ := by
  simp only [memFold, List.foldl_append]

/-- The member fold stays at most `M`. -/
theorem memFold_le : ∀ (m : ℕ) (w : List ℕ), m ≤ M → memFold Fam eι m w ≤ M
  | _, [], hm => hm
  | m, a :: w, _ => memFold_le (stepCode Fam eι m a) w (stepCode_le Fam eι m a)

/-- **The member codes along a word are the codes of the members reached** when the transport is defined. -/
theorem memFold_code (hstep : Fam.Stepwise) : ∀ (i : Fam.ι) (W : List (Fin V.pieces)), (Fam.trm i W).isSome →
    memFold Fam eι (eι i).val (W.map Fin.val) = (eι (nextMember Fam i W)).val
  | i, [], _ => by rw [nextMember_nil Fam hstep]; rfl
  | i, a :: W, h => by
    have h1 : (Fam.trm i ([a] ++ W)).isSome := h
    have ha := trm_left_of_isSome Fam hstep i [a] W h1
    have hW := trm_right_of_isSome Fam hstep i [a] W h1
    have hs : stepCode Fam eι (eι i).val a.val = (eι (nextMember Fam i [a])).val := by
      rw [stepCode_code, ha]
      rfl
    rw [List.map_cons, memFold_cons, hs, memFold_code hstep _ W hW, nextMember_append Fam hstep i [a] W h1]
    rfl

/-- The table of the step codes: the row of a piece code, the entry of a member code. -/
def memStepTable : List (List ℕ) :=
  (List.range V.pieces).map fun a => (List.range M).map fun m => stepCode Fam eι m a

/-- **The step of the member codes as a program**, read from the table of the step codes. -/
def memStepProgram : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB :=
  (getAt NB M).comp ((projectFirst NB NB).fanout ((getAt NL []).comp ((projectSecond NB NB).fanout
    (constant _ (listBitEncoding NL) (memStepTable Fam eι)))))

/-- The member step program computes the step code. -/
theorem memStepProgram_run (m a : ℕ) : (memStepProgram Fam eι).run (m, a) = stepCode Fam eι m a := by
  simp only [memStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    selectFramedListGetD_run, memStepTable, List.getElem?_map]
  by_cases ha : a < V.pieces
  · rw [List.getElem?_range ha]
    by_cases hm : m < M
    · simp [List.getElem?_range hm]
    · have hs : stepCode Fam eι m a = M := by
        unfold stepCode
        exact dite_eq_right fun h => hm h.1
      simp [hm, hs]
  · have hs : stepCode Fam eι m a = M := by
      unfold stepCode
      exact dite_eq_right fun h => ha h.2
    simp [ha, hs]

/-- **The member code reached along a word of piece codes as a program**, a fold capped by the size of `M`. -/
def memFoldProgram (m₀ : ℕ) : Program (List ℕ) ℕ NL NB :=
  (projectSecond unaryNatBitEncoding NB).comp ((cappedThreadFold NB NB (memStepProgram Fam eι) 0).comp
    ((constant NL (cappedThreadStateEncoding NB) (natBitEncoding.size M, m₀)).fanout (Program.identity NL)))

/-- The state after the member step program is the member fold. -/
theorem stateAfter_memStepProgram (m₀ : ℕ) (w : List ℕ) :
    stateAfter (memStepProgram Fam eι).run m₀ w = memFold Fam eι m₀ w := by
  have hst : (memStepProgram Fam eι).run = fun x => stepCode Fam eι x.1 x.2 :=
    funext fun x => memStepProgram_run Fam eι x.1 x.2
  simp only [stateAfter, hst]
  rfl

/-- The member fold program computes the member fold. -/
theorem memFoldProgram_run {m₀ : ℕ} (hm₀ : m₀ ≤ M) (w : List ℕ) :
    (memFoldProgram Fam eι m₀).run w = memFold Fam eι m₀ w := by
  have hrun := cappedThreadFold_run_of_prefixBound NB NB (memStepProgram Fam eι) 0 m₀ (natBitEncoding.size M) w
    fun consumed _ _ => by
      rw [stateAfter_memStepProgram, natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize]
      exact Nat.size_le_size (memFold_le Fam eι m₀ consumed hm₀)
  change ((cappedThreadFold NB NB (memStepProgram Fam eι) 0).run ((natBitEncoding.size M, m₀), w)).2 = _
  rw [hrun]
  exact (foldWords_eq_stateAfter _ _ _).trans (stateAfter_memStepProgram Fam eι m₀ w)

end Members

/-! ## The entries of a token from a table of the node codes -/

/-- **The coefficient rows** `(A e q)_{e < k, q < n}`. -/
def coeffRows {K : Type} (k n : ℕ) (A : ℕ → ℕ → K) : List (List K) :=
  (List.range k).map fun e => (List.range n).map fun q => A e q

/-- The coefficient rows have length `k`. -/
theorem length_coeffRows {K : Type} (k n : ℕ) (A : ℕ → ℕ → K) : (coeffRows k n A).length = k := by
  simp [coeffRows]

/-- The coefficient rows of `A` have coefficient `A e q` at `e < k` and `q < n`. -/
theorem rowsCoeff_coeffRows {k n e q : ℕ} (A : ℕ → ℕ → L.K) (he : e < k) (hq : q < n) :
    rowsCoeff (coeffRows k n A) e q = A e q := by
  simp [rowsCoeff, coeffRows, List.getD_eq_getElem?_getD, List.getElem?_range he, List.getElem?_range hq]

/-- The identity coefficient rows have the identity coefficient at every row `e < k`. -/
theorem rowsCoeff_coeffRows_id {k e : ℕ} (he : e < k) (q : ℕ) :
    rowsCoeff (coeffRows k k (idCoeff (L := L))) e q = idCoeff e q := by
  by_cases hq : q < k
  · exact rowsCoeff_coeffRows _ he hq
  · have h0 : rowsCoeff (coeffRows k k (idCoeff (L := L))) e q = 0 := by
      simp [rowsCoeff, coeffRows, List.getD_eq_getElem?_getD, List.getElem?_range he, hq]
    rw [h0]
    unfold idCoeff
    rw [ite_eq_right (by omega)]

/-- An entry of the table of a node code: a leaf flag, the coefficient rows of a leaf, the vector scheme of a join. -/
abbrev ItemU (K : Type) := Bool × (List (List K) × List (List (VTerm K)))

section Templates

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-- **The values of a leaf depend only on the coefficients of its vectors at the codes of its position.** -/
theorem leafVal_congr (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (i : Fam.ι) (U : List (Fin V.pieces))
    (k : ℕ) {A A' : ℕ → ℕ → L.K} (h : ∀ e < k, ∀ q < V.posDimU U, A e q = A' e q) :
    V.leafVal Fam eι Γ i U k A = V.leafVal Fam eι Γ i U k A' := by
  have hv : (VTrack.leaf (V := V) U k A).vops Γ = (VTrack.leaf (V := V) U k A').vops Γ := by
    show (Γ.flatMap fun G => List.ofFn fun b : Fin k =>
        R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.leafVecs U A b) =
      Γ.flatMap fun G => List.ofFn fun b : Fin k =>
        R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.leafVecs U A' b
    congr 1
    funext G
    congr 1
    funext b
    congr 1
    unfold leafVecs
    exact Finset.sum_congr rfl fun q hq => by rw [h b b.isLt q (Finset.mem_range.mp hq)]
  unfold leafVal
  rw [hv]

variable (laws) in
/-- **The table of a node**: the empty leaf of a node without children, the join and the empty leaf of a node with one
child, the joins of the comb of a node with at least two children, top first. -/
def nodeTemplateU (ν : DNode R) : List (ItemU L.K) :=
  match R.dOutputs ν with
  | [] => [(true, (coeffRows (R.dEdgeDim (R.dInput ν)) R.rdim fun e q => R.dCoeff laws ν e [] * R.regAt R.unit q, []))]
  | [o] => [(false, ([], trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg)
        (R.dEdgeDim (R.dInput ν)) 1 (R.dEdgeDim o) fun e _ b₂ => R.dCoeff laws ν e [b₂])),
      (true, (coeffRows 1 R.rdim fun _ q => R.regAt R.unit q, []))]
  | o₁ :: o₂ :: os =>
    (combSchU laws Γ₀ ν (R.dEdgeDim (R.dInput ν)) [R.dEdgeDim o₁] (R.dEdgeDim o₁) (o₂ :: os)).map
      fun v => (false, ([], v))

variable (laws) in
/-- **The table of a physical node**: the leaf of a slot with the identity rows, the table of an inner node. -/
def pTemplateU : PNode R → List (ItemU L.K)
  | .slot _ o => [(true, (coeffRows (R.posDim o) (R.posDim o) idCoeff, []))]
  | .inner _ ν => nodeTemplateU laws Γ₀ ν
  | _ => []

variable (V) in
/-- **The entry of an item of a table** at a member code and the pairs of pieces and class codes of the token. -/
def itemEntryU (m : ℕ) (chunk : List (ℕ × ℕ)) (it : ItemU L.K) : EntryU L.K :=
  if it.1 then ((true, ((V.leafProgram Fam eι (Γ₀ ++ lineUnits R)).run ((chunk.map Prod.fst, m), it.2.1), (m, chunk))),
      ([], ([], ([], 0))))
  else joinEntryU it.2.2

/-- The entry of a leaf item. -/
theorem itemEntryU_leaf (i : Fam.ι) (s : ℕ) (U : List (Fin V.pieces)) (hU : U.length ≤ 1) (k n : ℕ)
    (A : ℕ → ℕ → L.K) (hA : ∀ e < k, ∀ q < V.posDimU U, rowsCoeff (coeffRows k n A) e q = A e q) :
    V.itemEntryU Fam eι Γ₀ (eι i).val ((U.map Fin.val).zip (codesAt gc s U.length)) (true, (coeffRows k n A, [])) =
      V.leafEntryU Fam eι Γ₀ gc i s U k A := by
  have hfst : ((U.map Fin.val).zip (codesAt gc s U.length)).map Prod.fst = U.map Fin.val :=
    List.map_fst_zip (by simp [codesAt])
  have hrun := V.leafProgram_run Fam eι (Γ₀ ++ lineUnits R) i hU (coeffRows k n A)
  rw [length_coeffRows] at hrun
  unfold itemEntryU leafEntryU
  rw [ite_eq_left rfl, hfst, hrun, leafVal_congr Fam eι (Γ₀ ++ lineUnits R) i U k hA]
  rfl

/-- The entry of a join item is the join entry of its vector terms. -/
theorem itemEntryU_join (m : ℕ) (chunk : List (ℕ × ℕ)) (v : List (List (VTerm L.K))) :
    V.itemEntryU Fam eι Γ₀ m chunk (false, ([], v)) = joinEntryU v := by
  unfold itemEntryU
  rw [ite_eq_right Bool.false_ne_true]

/-- **The table of a token gives the entries of the token** (Section 15): at the code of a member, the pieces of the
token and their class codes. -/
theorem template_entries (i : Fam.ι) (s : ℕ) (b : Bool) (tk : Option (Fin R.letters) ⊕ DNode R)
    (U : List (Fin V.pieces)) (hU : U.length = tokLetters tk) :
    (pTemplateU laws Γ₀ (R.physTok b tk)).map
        (V.itemEntryU Fam eι Γ₀ (eι i).val ((U.map Fin.val).zip (codesAt gc s U.length))) =
      V.tokEntriesU Fam eι Γ₀ gc i s tk U := by
  rcases tk with o | ν
  · have hU1 : U.length ≤ 1 := by
      rw [hU]
      simp only [tokLetters, Sum.elim_inl]
      split <;> omega
    change [V.itemEntryU Fam eι Γ₀ (eι i).val ((U.map Fin.val).zip (codesAt gc s U.length))
        (true, (coeffRows (R.posDim o) (R.posDim o) idCoeff, []))] =
      [V.leafEntryU Fam eι Γ₀ gc i s U (R.posDim o) idCoeff]
    rw [itemEntryU_leaf Fam eι Γ₀ gc i s U hU1 _ _ idCoeff fun e he q _ => rowsCoeff_coeffRows_id he q]
  · obtain rfl : U = [] := List.length_eq_zero_iff.mp (by simpa [tokLetters] using hU)
    change (nodeTemplateU laws Γ₀ ν).map (V.itemEntryU Fam eι Γ₀ (eι i).val
      ((([] : List (Fin V.pieces)).map Fin.val).zip (codesAt gc s 0))) = V.nodeEntriesU Fam eι Γ₀ gc i s ν
    unfold nodeTemplateU nodeEntriesU
    rcases h : R.dOutputs ν with _ | ⟨o₁, _ | ⟨o₂, os⟩⟩
    · simp only [List.map_cons, List.map_nil]
      congr 1
      exact itemEntryU_leaf Fam eι Γ₀ gc i s [] (by simp) _ _ _ fun e he q hq => rowsCoeff_coeffRows _ he hq
    · simp only [List.map_cons, List.map_nil, itemEntryU_join]
      congr 2
      exact itemEntryU_leaf Fam eι Γ₀ gc i s [] (by simp) _ _ _ fun e he q hq => rowsCoeff_coeffRows _ he hq
    · rw [List.map_map]
      exact List.map_congr_left fun v _ => itemEntryU_join Fam eι Γ₀ _ _ v

/-! ## The entries of a flat preorder -/

variable (V) in
/-- **The entries of a list of physical nodes read token by token** from a member code and the pairs of pieces and
class codes: each token at the member code reached after the pieces before it. -/
def progEntriesU (m : ℕ) : List (PNode R) → List (ℕ × ℕ) → List (EntryU L.K)
  | [], _ => []
  | p :: F, prs => (pTemplateU laws Γ₀ p).map (V.itemEntryU Fam eι Γ₀ m (prs.take (R.pLetters p))) ++
      progEntriesU (memFold Fam eι m ((prs.take (R.pLetters p)).map Prod.fst)) F (prs.drop (R.pLetters p))

/-- The letters of a physical token are the letters of the token. -/
theorem pLetters_physTok (b : Bool) (tk : Option (Fin R.letters) ⊕ DNode R) :
    R.pLetters (R.physTok b tk) = tokLetters tk := by
  rcases tk with (_ | _) | _ <;> rfl

/-- The first `n` codes at position `s` among `m` are the first `min n m` codes. -/
theorem codesAt_take (s n m : ℕ) : (codesAt gc s m).take n = codesAt gc s (min n m) := by
  simp only [codesAt]
  rw [← List.map_take, List.take_range]

/-- Taking `n` entries of a zip is the zip of the first `n` entries of each list. -/
theorem zip_take' {α β : Type} (l₁ : List α) (l₂ : List β) (n : ℕ) :
    (l₁.zip l₂).take n = (l₁.take n).zip (l₂.take n) := by
  simp only [List.zip_eq_zipWith, List.take_zipWith]

/-- Dropping `n` entries of a zip is the zip of the lists with `n` entries dropped. -/
theorem zip_drop' {α β : Type} (l₁ : List α) (l₂ : List β) (n : ℕ) :
    (l₁.zip l₂).drop n = (l₁.drop n).zip (l₂.drop n) := by
  simp only [List.zip_eq_zipWith, List.drop_zipWith]

/-- Dropping `n` codes at position `s` among `m` leaves the `m - n` codes at `s + n`. -/
theorem codesAt_drop (s n m : ℕ) : (codesAt gc s m).drop n = codesAt gc (s + n) (m - n) := by
  by_cases h : n ≤ m
  · have e := codesAt_add gc s n (m - n)
    rw [Nat.add_sub_cancel' h] at e
    rw [e, List.drop_left' (by simp [codesAt])]
  · rw [List.drop_of_length_le (by simp [codesAt]; omega), Nat.sub_eq_zero_of_le (by omega)]
    rfl

/-- **The entries of the flat preorder read with member codes are the entries read token by token** (Section 15),
when the transport along the word is defined. -/
theorem progEntriesU_eq (hstep : Fam.Stepwise) (b : Bool) : ∀ (i : Fam.ι) (s : ℕ)
    (F : List (Option (Fin R.letters) ⊕ DNode R)) (ps : List (Fin V.pieces)),
    ps.length = (F.map tokLetters).sum → (Fam.trm i ps).isSome →
    V.progEntriesU Fam eι Γ₀ (eι i).val (F.map (R.physTok b)) ((ps.map Fin.val).zip (codesAt gc s ps.length)) =
      V.entriesTok Fam eι Γ₀ gc i s F ps
  | _, _, [], _, _, _ => rfl
  | i, s, tk :: F, ps, hlen, halive => by
    have hn : tokLetters tk ≤ ps.length := by simp only [List.map_cons, List.sum_cons] at hlen; omega
    have htl : (ps.take (tokLetters tk)).length = tokLetters tk := by simp; omega
    have hsplit : ps = ps.take (tokLetters tk) ++ ps.drop (tokLetters tk) := (List.take_append_drop _ _).symm
    have halive₁ : (Fam.trm i (ps.take (tokLetters tk))).isSome :=
      isSome_trm_left Fam hstep i _ (ps.drop (tokLetters tk)) (by rw [← hsplit]; exact halive)
    have halive₂ : (Fam.trm (nextMember Fam i (ps.take (tokLetters tk))) (ps.drop (tokLetters tk))).isSome :=
      trm_right_of_isSome Fam hstep i _ _ (by rw [← hsplit]; exact halive)
    have htake : ((ps.map Fin.val).zip (codesAt gc s ps.length)).take (tokLetters tk) =
        ((ps.take (tokLetters tk)).map Fin.val).zip (codesAt gc s (ps.take (tokLetters tk)).length) := by
      rw [zip_take', codesAt_take, htl, List.map_take, Nat.min_eq_left hn]
    have hdrop : ((ps.map Fin.val).zip (codesAt gc s ps.length)).drop (tokLetters tk) =
        ((ps.drop (tokLetters tk)).map Fin.val).zip
          (codesAt gc (s + tokLetters tk) (ps.drop (tokLetters tk)).length) := by
      rw [zip_drop', codesAt_drop, List.map_drop, List.length_drop]
    have hfst : (((ps.take (tokLetters tk)).map Fin.val).zip
        (codesAt gc s (ps.take (tokLetters tk)).length)).map Prod.fst = (ps.take (tokLetters tk)).map Fin.val :=
      List.map_fst_zip (by simp [codesAt])
    rw [List.map_cons, progEntriesU, pLetters_physTok, htake, hdrop, hfst, memFold_code Fam eι hstep i _ halive₁,
      template_entries Fam eι Γ₀ gc i s b tk _ htl, entriesTok_cons,
      progEntriesU_eq hstep b _ _ F _ (by simp only [List.map_cons, List.sum_cons] at hlen; simp; omega) halive₂]

end Templates

/-! ## The program -/

section Programs

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- The encoding of a list of vector terms. -/
abbrev vtermsBits (L : ExactFieldPresentation) : BitEncoding (List (VTerm (recPres L).K)) :=
  listBitEncoding (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB)))
    (recPres L).bitEncoding)

/-- The encoding of an item of a table. -/
abbrev itemBits (L : ExactFieldPresentation) : BitEncoding (ItemU (recPres L).K) :=
  prodBitEncoding boolBitEncoding (prodBitEncoding (LeafProg.KLL L) (listBitEncoding (vtermsBits L)))

/-- The encoding of a member code with the pairs of pieces and class codes of a token. -/
abbrev entryCtxBits : BitEncoding (ℕ × List (ℕ × ℕ)) := prodBitEncoding NB (listBitEncoding (prodBitEncoding NB NB))

/-- **The encoding of an entry** (the encoding `entryXBits` of the key extension, with its extra component written
out). -/
abbrev entryUBits (L : ExactFieldPresentation) : BitEncoding (EntryU (recPres L).K) :=
  prodBitEncoding (prodBitEncoding boolBitEncoding (prodBitEncoding (nodeValBits (recPres L)) entryCtxBits))
    (joinDataBits (recPres L))

variable (V) in
/-- **The entry of an item of a table as a program** (`itemEntryU`). -/
def itemProgram : Program (ItemU (recPres L).K × (ℕ × List (ℕ × ℕ)))
    (EntryU (recPres L).K)
    (prodBitEncoding (itemBits L) entryCtxBits) (entryUBits L) :=
  let I := prodBitEncoding (itemBits L) entryCtxBits
  let it := projectFirst (itemBits L) entryCtxBits
  let ctx := projectSecond (itemBits L) entryCtxBits
  let flag := (projectFirst boolBitEncoding _).comp it
  let rest := (projectSecond boolBitEncoding _).comp it
  let rows := (projectFirst (LeafProg.KLL L) (listBitEncoding (vtermsBits L))).comp rest
  let vsch := (projectSecond (LeafProg.KLL L) (listBitEncoding (vtermsBits L))).comp rest
  let m := (projectFirst NB (listBitEncoding (prodBitEncoding NB NB))).comp ctx
  let chunk := (projectSecond NB (listBitEncoding (prodBitEncoding NB NB))).comp ctx
  let ws := (mapFramedList (projectFirst NB NB)).comp chunk
  let val := (V.leafProgram Fam eι (Γ₀ ++ lineUnits R)).comp ((ws.fanout m).fanout rows)
  let leafE := ((constant I boolBitEncoding true).fanout (val.fanout (m.fanout chunk))).fanout
    (constant I (joinDataBits (recPres L)) ([], ([], ([], 0))))
  let joinE := ((constant I boolBitEncoding false).fanout
      (constant I (prodBitEncoding (nodeValBits (recPres L)) entryCtxBits) (x₀U (recPres L).K))).fanout
    ((constant I (listBitEncoding (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB)))))
      []).fanout (vsch.fanout (constant I (prodBitEncoding NL NB) ([], 0))))
  (selectByBool (entryUBits L)).comp (flag.fanout (leafE.fanout joinE))

/-- The item program computes the entry of an item. -/
theorem itemProgram_run (it : ItemU L.K) (m : ℕ) (chunk : List (ℕ × ℕ)) :
    (V.itemProgram Fam eι Γ₀).run (it, (m, chunk)) = V.itemEntryU Fam eι Γ₀ m chunk it := by
  obtain ⟨flag, rows, vsch⟩ := it
  simp only [itemProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    selectByBool_run, itemEntryU]
  cases flag <;> rfl

variable (V) in
/-- **The entries of a token as a program**: the items of the table of its node code at its member code and pairs. -/
def tokProgram (C : R.PhysCodes) : Program (Fin C.nodes × (ℕ × List (ℕ × ℕ)))
    (List (EntryU (recPres L).K))
    (prodBitEncoding (finBitEncoding C.nodes) entryCtxBits) (listBitEncoding (entryUBits L)) :=
  letI : Inhabited (Fin C.nodes) := ⟨C.enc (.root true)⟩
  let tmpl := (finiteFunctionProgram (finBitEncoding C.nodes) (listBitEncoding (itemBits L))
    fun k => pTemplateU laws Γ₀ (C.dec k)).comp (projectFirst (finBitEncoding C.nodes) entryCtxBits)
  (mapFramedList (V.itemProgram Fam eι Γ₀)).comp ((attachRetainedToFramedList (itemBits L) entryCtxBits).comp
    (tmpl.fanout (projectSecond (finBitEncoding C.nodes) entryCtxBits)))

/-- The token program computes the entry of a token. -/
theorem tokProgram_run (C : R.PhysCodes) (k : Fin C.nodes) (m : ℕ) (chunk : List (ℕ × ℕ)) :
    (V.tokProgram Fam eι Γ₀ C).run (k, (m, chunk)) =
      (pTemplateU laws Γ₀ (C.dec k)).map (V.itemEntryU Fam eι Γ₀ m chunk) := by
  let _inst : Inhabited (Fin C.nodes) := ⟨C.enc (.root true)⟩
  simp only [tokProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, finiteFunctionProgram_run, List.map_map]
  exact List.map_congr_left fun it _ => itemProgram_run Fam eι Γ₀ it m chunk

variable (V) in
/-- **The program of the preorder entries** from programs of the node codes of the flat preorder and of the pairs of
pieces and class codes: the pairs split by the letters of the tokens, the member code of each token reached from `m₀`
along the pieces before it, and the entries of every token. -/
def entriesProgramU {X : Type} {eX : BitEncoding X} (C : R.PhysCodes) (m₀ : ℕ)
    (tok : Program X (List (Fin C.nodes)) eX (listBitEncoding (finBitEncoding C.nodes)))
    (prs : Program X (List (ℕ × ℕ)) eX (listBitEncoding (prodBitEncoding NB NB))) :
    Program X (List (EntryU (recPres L).K)) eX
      (listBitEncoding (entryUBits L)) :=
  letI : Inhabited (Fin C.nodes) := ⟨C.enc (.root true)⟩
  let PB := prodBitEncoding NB NB
  let FB := finBitEncoding C.nodes
  let lens := (mapFramedList (finiteFunctionProgram FB NB fun k => R.pLetters (C.dec k))).comp tok
  let chunks := (splitLengthsFramedList PB).comp (lens.fanout prs)
  let memAt : Program (ℕ × X) ℕ (prodBitEncoding NB eX) NB :=
    (memFoldProgram Fam eι m₀).comp ((mapFramedList (projectFirst NB NB)).comp ((flattenFramedList PB).comp
      ((takeFramedList (listBitEncoding PB)).comp ((projectFirst NB eX).fanout (chunks.comp (projectSecond NB eX))))))
  let mems := mapOver ((rangeLen FB).comp tok) memAt
  let data := (zipFramedListsWithDefault FB entryCtxBits (0, [])).comp
    (tok.fanout ((zipFramedListsWithDefault NB (listBitEncoding PB) []).comp (mems.fanout chunks)))
  (flattenFramedList (entryUBits L)).comp ((mapFramedList (V.tokProgram Fam eι Γ₀ C)).comp data)

/-- The entries of the tokens with the member codes reached along the chunks before them. -/
theorem flatten_tokens (C : R.PhysCodes) : ∀ (m₀ : ℕ) (toks : List (Fin C.nodes)) (prs : List (ℕ × ℕ)),
    ((toks.zip (((List.range toks.length).map fun t => memFold Fam eι m₀
        ((((toks.map fun k => R.pLetters (C.dec k)).splitLengths prs).take t).flatten.map Prod.fst)).zip
        ((toks.map fun k => R.pLetters (C.dec k)).splitLengths prs))).map
        fun e => (pTemplateU laws Γ₀ (C.dec e.1)).map (V.itemEntryU Fam eι Γ₀ e.2.1 e.2.2)).flatten =
      V.progEntriesU Fam eι Γ₀ m₀ (toks.map C.dec) prs
  | _, [], _ => rfl
  | m₀, k :: toks, prs => by
    conv_rhs => rw [List.map_cons, progEntriesU]
    rw [← flatten_tokens C (memFold Fam eι m₀ ((prs.take (R.pLetters (C.dec k))).map Prod.fst)) toks
      (prs.drop (R.pLetters (C.dec k)))]
    simp only [List.map_cons, List.length_cons, List.range_succ_eq_map, List.splitLengths_cons, List.take_zero,
      List.flatten_nil, List.map_nil, List.zip_cons_cons, List.flatten_cons, List.map_map, Function.comp_def,
      Nat.succ_eq_add_one, List.take_succ_cons, List.map_append, memFold_append, memFold_nil]

/-- The finite function program computes the function. -/
theorem finiteFunctionProgram_run_eq_fun {In Out : Type} [Fintype In] [BEq In] [LawfulBEq In] [Inhabited In]
    (inputEncoding : BitEncoding In) (outputEncoding : BitEncoding Out) (function : In → Out) :
    (finiteFunctionProgram inputEncoding outputEncoding function).run = function :=
  funext (finiteFunctionProgram_run inputEncoding outputEncoding function)

/-- The entries program computes the preorder entries. -/
theorem entriesProgramU_run {X : Type} {eX : BitEncoding X} (C : R.PhysCodes) {m₀ : ℕ} (hm₀ : m₀ ≤ M)
    (tok : Program X (List (Fin C.nodes)) eX (listBitEncoding (finBitEncoding C.nodes)))
    (prs : Program X (List (ℕ × ℕ)) eX (listBitEncoding (prodBitEncoding NB NB))) (x : X) :
    (V.entriesProgramU Fam eι Γ₀ C m₀ tok prs).run x =
      V.progEntriesU Fam eι Γ₀ m₀ ((tok.run x).map C.dec) (prs.run x) := by
  rw [← flatten_tokens Fam eι Γ₀ C m₀ (tok.run x) (prs.run x)]
  simp only [entriesProgramU, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    finiteFunctionProgram_run_eq_fun, splitLengthsFramedList_run, mapOver_run, rangeLen_run, projectFirst_run,
    projectSecond_run, takeFramedList_run, memFoldProgram_run Fam eι hm₀]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp),
    zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp)]
  congr 1
  exact List.map_congr_left fun e _ => tokProgram_run Fam eι Γ₀ C e.1 e.2.1 e.2.2

end Programs

end VerificationData

end SymPlGH.Evaluation.Odd.Record
