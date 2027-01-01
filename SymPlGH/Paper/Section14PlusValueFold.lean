module

public import SymPlGH.Paper.Section14PlusValueSummary
public import SymPlGH.Paper.Section14PlusLocalExpandP
public import SymPlGH.Evaluation.Odd.Record.ExprSignatureMap
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedList

/-!
# The summary of a labelled expression computed by a stack machine (Lemmas 14.36 and 14.37)

An expression is written as its list of nodes in prefix order (`preN`), one letter for every label of the expression,
and paired with the code of a labelling (`Expr.encode`), which lists the labels in the same order. Read backwards, the
pairs are consumed by a stack machine with finitely many stack letters (`sumStep`): a coupon, an identity or a reader
pushes the code of its summary, a composite or a tensor product pops the summaries of its two arms and pushes the code
of its own (`valComb`, `valTens`). At the end the stack holds the code of the summary of the expression
(`foldl_sumStep_rev`), when every node of the expression has words of length at most `N`.

* `NTok`, `preN`, `Narrow`: the letters of the nodes, the list of the nodes, the expressions with short words;
* `finStackP`: **a stack machine with finitely many stack letters is a program**;
* `foldl_sumStep_rev`: **the machine computes the summary**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB ifProgram ifProgram_run)
open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

/-! ## The nodes of an expression in prefix order -/

/-- **The letters of the nodes of expressions**: a coupon, an identity of a short word, a reader and the slot of a
reader, a composite, a tensor product. -/
inductive NTok (n c N : ℕ) where
  | coupon (k : Fin c)
  | idw (w : BoundedList (Fin n) N)
  | read (a : Fin n)
  | rslot
  | comp
  | tensor
  | bad
  deriving DecidableEq, Fintype

variable {n : ℕ} {S₀ : CouponSignature n} (N : ℕ) {α' β' : Type}

/-- The letter of an identity. -/
def idTok (w : List (Fin n)) : NTok n S₀.coupons N := if h : w.length ≤ N then .idw ⟨w, h⟩ else .bad

/-- **The nodes of an expression in prefix order**, a reader with the letter of its slot. -/
def preN : ∀ {u v : List (Fin n)}, Expr S₀ u v → List (NTok n S₀.coupons N)
  | _, _, .coupon k => [.coupon k]
  | _, _, .id w => [idTok (S₀ := S₀) N w]
  | _, _, .read a => [.read a, .rslot]
  | _, _, .comp f g => .comp :: (preN f ++ preN g)
  | _, _, .tensor f g => .tensor :: (preN f ++ preN g)

theorem length_preN : ∀ {u v : List (Fin n)} (e : Expr S₀ u v), (preN N e).length = e.arity
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by simp [preN, Expr.arity, length_preN f, length_preN g]; omega
  | _, _, .tensor f g => by simp [preN, Expr.arity, length_preN f, length_preN g]; omega

/-- **The expressions whose nodes all have words of length at most `N`.** -/
def Narrow : ∀ {u v : List (Fin n)}, Expr S₀ u v → Prop
  | _, _, .coupon k => (S₀.input k).length ≤ N ∧ (S₀.output k).length ≤ N
  | _, _, .id w => w.length ≤ N
  | _, _, .read _ => 1 ≤ N
  | _, _, .comp (u := u) (w := w) f g => u.length ≤ N ∧ w.length ≤ N ∧ Narrow f ∧ Narrow g
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g =>
      (u ++ u').length ≤ N ∧ (v ++ v').length ≤ N ∧ Narrow f ∧ Narrow g

theorem narrow_words : ∀ {u v : List (Fin n)} (e : Expr S₀ u v), Narrow N e → u.length ≤ N ∧ v.length ≤ N
  | _, _, .coupon _, h => h
  | _, _, .id _, h => ⟨h, h⟩
  | _, _, .read _, h => ⟨(h : 1 ≤ N), (h : 1 ≤ N)⟩
  | _, _, .comp _ _, h => ⟨h.1, h.2.1⟩
  | _, _, .tensor _ _, h => ⟨h.1, h.2.1⟩

/-! ## A stack machine with finitely many stack letters -/

section FinStack

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (eβ : BitEncoding β) (dflt : α)
  (δ : β × (α × α) → Fin 3 × Option α)

/-- The push of a step. -/
def pushOf (o : Option α) : List α := o.toList

/-- **One step of a stack machine**: the two top letters read, some of them popped, at most one letter pushed. -/
def finStackStep (st : List α) (b : β) : List α :=
  let r := δ (b, (st.getD 0 dflt, st.getD 1 dflt))
  pushOf r.2 ++ st.drop r.1

/-- The encoding of the stack letters. -/
abbrev stkBits : BitEncoding α := finiteTypeBitEncoding α

/-- The encoding of the results of a step. -/
abbrev resBits : BitEncoding (Fin 3 × Option α) := finiteTypeBitEncoding (Fin 3 × Option α)

/-- **One step of a stack machine, as a program.** -/
def finStackStepP : Program (List α × β) (List α) (prodBitEncoding (listBitEncoding (stkBits (α := α))) eβ)
    (listBitEncoding (stkBits (α := α))) :=
  let E := stkBits (α := α)
  let I := prodBitEncoding (listBitEncoding E) eβ
  let st : Program _ (List α) I (listBitEncoding E) := projectFirst _ _
  let b : Program _ β I eβ := projectSecond _ _
  let top (i : ℕ) : Program _ α I E := (selectFramedListGetD E dflt).comp ((constant I NB i).fanout st)
  let r : Program _ (Fin 3 × Option α) I (resBits (α := α)) :=
    (ofFiniteDomain (prodBitEncoding eβ (prodBitEncoding E E)) _ δ).comp (b.fanout ((top 0).fanout (top 1)))
  let push : Program _ (List α) I (listBitEncoding E) :=
    (ofFiniteDomain _ (listBitEncoding E) (fun p : Fin 3 × Option α => pushOf p.2)).comp r
  let isP (j : Fin 3) : Program _ Bool I boolBitEncoding :=
    (ofFiniteDomain _ boolBitEncoding (fun p : Fin 3 × Option α => decide (p.1 = j))).comp r
  let dropped : Program _ (List α) I (listBitEncoding E) :=
    ifProgram (isP 0) st (ifProgram (isP 1) ((dropPrefixFramedList E 1).comp st)
      ((dropPrefixFramedList E 2).comp st))
  (appendFramedList E).comp (push.fanout dropped)

theorem finStackStepP_run (st : List α) (b : β) :
    (finStackStepP eβ dflt δ).run (st, b) = finStackStep dflt δ st b := by
  simp only [finStackStepP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectFramedListGetD_run, ofFiniteDomain_run, ifProgram_run, dropPrefixFramedList_run,
    appendFramedList_run, finStackStep, List.getD_eq_getElem?_getD]
  generalize δ (b, (st[0]?.getD dflt, st[1]?.getD dflt)) = r
  obtain ⟨j, o⟩ := r
  fin_cases j <;> simp

theorem length_finStackStep (st : List α) (b : β) : (finStackStep dflt δ st b).length ≤ st.length + 1 := by
  unfold finStackStep pushOf
  generalize δ (b, (st.getD 0 dflt, st.getD 1 dflt)) = r
  obtain ⟨j, o⟩ := r
  cases o <;> simp <;> omega

/-- The uniform bound of the bits of a stack letter. -/
abbrev stkBound : ℕ := ∑ a : α, (stkBits (α := α)).size a

theorem finStackStep_bound :
    IntermediateStateSizeBound (listBitEncoding (stkBits (α := α))) eβ (finStackStepP eβ dflt δ).run
      (monomialMajorant (4 * (stkBound (α := α) + 2)) 1) := by
  intro init entries consumed remaining hsplit
  have hrun : TM2ThreadedListFold.stateAfter (finStackStepP eβ dflt δ).run init consumed =
      consumed.foldl (finStackStep dflt δ) init := by
    simp only [TM2ThreadedListFold.stateAfter]
    congr 1
    funext st b
    exact finStackStepP_run eβ dflt δ st b
  rw [hrun]
  have hlen : ∀ (xs : List β) (st : List α), (xs.foldl (finStackStep dflt δ) st).length ≤ st.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro st; simp
    | cons x xs ih =>
        intro st
        rw [List.foldl_cons]
        have := ih (finStackStep dflt δ st x)
        have := length_finStackStep dflt δ st x
        simp only [List.length_cons]
        omega
  have hsz := listBitEncoding_size_le (stkBits (α := α)) (consumed.foldl (finStackStep dflt δ) init)
    (stkBound (α := α)) (fun a _ => finiteTypeBitEncoding_size_le_uniform α a)
  have hin : (TM2ThreadedListFold.inputEncoding (listBitEncoding (stkBits (α := α))) eβ).size (init, entries) =
      2 * (listBitEncoding (stkBits (α := α))).size init + 1 + (listBitEncoding eβ).size entries :=
    prodBitEncoding_size _ _ _
  have l1 := length_le_listBitEncodingSize (stkBits (α := α)) init
  have l2 := length_le_listBitEncodingSize eβ entries
  have l3 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have h4 := hlen consumed init
  generalize (TM2ThreadedListFold.inputEncoding (listBitEncoding (stkBits (α := α))) eβ).size (init, entries) = m
    at hin ⊢
  rw [monomialMajorant_eval, pow_one]
  have hl : (consumed.foldl (finStackStep dflt δ) init).length ≤ m := by omega
  have hm : 1 ≤ m := by omega
  have e1 : (consumed.foldl (finStackStep dflt δ) init).length * (stkBound (α := α) + 1) ≤
      m * (stkBound (α := α) + 1) := Nat.mul_le_mul_right _ hl
  have e2 : 2 * (m * (stkBound (α := α) + 1) + 1) ≤ 4 * (stkBound (α := α) + 2) * (m + 1) := by nlinarith
  exact le_trans hsz (le_trans (by omega) e2)

/-- **A stack machine with finitely many stack letters is a program**, run from a given stack over a list of
letters. -/
def finStackP : Program (List α × List β) (List α)
    (prodBitEncoding (listBitEncoding (stkBits (α := α))) (listBitEncoding eβ)) (listBitEncoding (stkBits (α := α))) :=
  threadedListFold (listBitEncoding (stkBits (α := α))) eβ (finStackStepP eβ dflt δ) _ 1 (finStackStep_bound eβ dflt δ)

theorem finStackP_run (st : List α) (bs : List β) :
    (finStackP eβ dflt δ).run (st, bs) = bs.foldl (finStackStep dflt δ) st := by
  simp only [finStackP, threadedListFold_run, TM2ThreadedListFold.foldWords]
  congr 1
  funext s b
  exact finStackStepP_run eβ dflt δ s b

end FinStack

/-! ## The machine of the summaries -/

section Summaries

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {act : H → R.Perms → R.Perms} (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (f : Fin S₀.coupons → Fin S.coupons) (hin : ∀ k, S.input (f k) = S₀.input k)
  (hout : ∀ k, S.output (f k) = S₀.output k) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The summary of an expression carried to the signature `S`.** -/
def valSum₀ {u v : List (Fin n)} (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms readers e) : ValSum T :=
  valSum T laws mat A readers hreaders (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ)

/-- The summaries of the short expressions carried to the signature `S`. -/
def valSumSet₀ : Set (ValSum T) :=
  {s | ∃ (u v : List (Fin n)) (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms readers e), u.length ≤ N ∧ v.length ≤ N ∧
    valSum₀ T laws mat A readers hreaders f hin hout e ℓ = s}

/-- **Finitely many summaries of short expressions**, when the values at the unit of the carried expressions at every
pair of short words and every right lift lie on finitely many rays. -/
theorem valSum₀_finite [Finite H] [Finite R.Perms]
    (hR : ∀ (u v : List (Fin n)) (ρ : H), u.length ≤ N → v.length ≤ N →
      (projectiveRay L.K '' {W | ∃ (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms readers e),
        W = T.unitL laws mat A readers hreaders ρ (Expr.mapSig f hin hout e)
          (Expr.labelsMap R.Perms readers f hin hout e ℓ)}).Finite) :
    (valSumSet₀ N T laws mat A readers hreaders f hin hout).Finite := by
  let Bd : Set (List (Fin n) × List (Fin n)) := {uv | uv.1.length ≤ N ∧ uv.2.length ≤ N}
  have hBd : Bd.Finite := by
    refine ((List.finite_length_le (Fin n) N).prod (List.finite_length_le (Fin n) N)).subset ?_
    intro uv huv
    exact ⟨huv.1, huv.2⟩
  let piece : (uv : List (Fin n) × List (Fin n)) → Set (ValSum T) := fun uv =>
    Sigma.mk uv '' ((Set.univ : Set R.Perms) ×ˢ Set.pi Set.univ fun ρ =>
      projectiveRay L.K '' {W | ∃ (e : Expr S₀ uv.1 uv.2) (ℓ : Expr.Labels R.Perms readers e),
        W = T.unitL laws mat A readers hreaders ρ (Expr.mapSig f hin hout e)
          (Expr.labelsMap R.Perms readers f hin hout e ℓ)})
  have hU : (⋃ uv ∈ Bd, piece uv).Finite := hBd.biUnion fun uv huv =>
    ((Set.finite_univ.prod (Set.Finite.pi fun ρ => hR uv.1 uv.2 ρ huv.1 huv.2))).image _
  refine hU.subset ?_
  rintro _ ⟨u, v, e, ℓ, hu, hv, rfl⟩
  refine Set.mem_biUnion (x := (u, v)) ⟨hu, hv⟩ ?_
  refine ⟨(Expr.top (Expr.mapSig f hin hout e) (Expr.labelsMap R.Perms readers f hin hout e ℓ),
    fun ρ => projectiveRay L.K (T.unitL laws mat A readers hreaders ρ (Expr.mapSig f hin hout e)
      (Expr.labelsMap R.Perms readers f hin hout e ℓ))), ⟨trivial, ?_⟩, rfl⟩
  intro ρ _
  exact ⟨_, ⟨e, ℓ, rfl⟩, rfl⟩

variable (hfin : (valSumSet₀ N T laws mat A readers hreaders f hin hout).Finite)

/-- The number of codes of summaries. -/
abbrev sumCount : ℕ := hfin.toFinset.card

/-- The code of a summary, when it is one of a short expression. -/
def sumEnc (s : ValSum T) : Option (Fin (sumCount N T laws mat A readers hreaders f hin hout hfin)) :=
  if h : s ∈ hfin.toFinset then some (hfin.toFinset.equivFin ⟨s, h⟩) else none

/-- The summary of a code. -/
def sumDec (i : Fin (sumCount N T laws mat A readers hreaders f hin hout hfin)) : ValSum T :=
  (hfin.toFinset.equivFin.symm i).1

theorem sumEnc_spec {s : ValSum T} (hs : s ∈ valSumSet₀ N T laws mat A readers hreaders f hin hout) :
    ∃ i, sumEnc N T laws mat A readers hreaders f hin hout hfin s = some i ∧ sumDec N T laws mat A readers hreaders f hin hout hfin i = s := by
  have h : s ∈ hfin.toFinset := hfin.mem_toFinset.mpr hs
  exact ⟨hfin.toFinset.equivFin ⟨s, h⟩, by simp [sumEnc, h], by simp [sumDec]⟩

/-- The stack letters of the machine: the code of a summary, a pending slot of a reader, or nothing. -/
abbrev SEnt := Option (Fin (sumCount N T laws mat A readers hreaders f hin hout hfin) ⊕ Fin d)

/-- The stack letter of a summary. -/
def sumEnt (s : ValSum T) : SEnt N T laws mat A readers hreaders f hin hout hfin (d := d) :=
  (sumEnc N T laws mat A readers hreaders f hin hout hfin s).map Sum.inl

/-- **The step of the machine of the summaries.** -/
def sumDelta (x : (NTok n S₀.coupons N × Fin d) × (SEnt N T laws mat A readers hreaders f hin hout hfin (d := d) ×
    SEnt N T laws mat A readers hreaders f hin hout hfin (d := d))) :
    Fin 3 × Option (SEnt N T laws mat A readers hreaders f hin hout hfin (d := d)) :=
  match x.1.1, Expr.decodePerm code x.1.2, x.2 with
  | .coupon k, some g, _ => (0, some (sumEnt N T laws mat A readers hreaders f hin hout hfin
      (valSum₀ T laws mat A readers hreaders f hin hout (Expr.coupon k) g)))
  | .idw w, some g, _ => (0, some (sumEnt N T laws mat A readers hreaders f hin hout hfin
      (valSum₀ T laws mat A readers hreaders f hin hout (Expr.id (S := S₀) w.1) g)))
  | .rslot, _, _ => (0, some (some (Sum.inr x.1.2)))
  | .read a, some g, (some (Sum.inr c), _) =>
      if h : c.val < readers a then
        (1, some (sumEnt N T laws mat A readers hreaders f hin hout hfin
          (valSum₀ T laws mat A readers hreaders f hin hout (Expr.read (S := S₀) a) (g, ⟨c.val, h⟩))))
      else (0, some none)
  | .comp, some g, (some (Sum.inl i), some (Sum.inl j)) =>
      (2, some (sumEnt N T laws mat A readers hreaders f hin hout hfin
        (valComb T laws mat A readers hreaders (sumDec N T laws mat A readers hreaders f hin hout hfin i)
          (sumDec N T laws mat A readers hreaders f hin hout hfin j) g)))
  | .tensor, some g, (some (Sum.inl i), some (Sum.inl j)) =>
      (2, some (sumEnt N T laws mat A readers hreaders f hin hout hfin
        (valTens T laws mat A readers hreaders (sumDec N T laws mat A readers hreaders f hin hout hfin i)
          (sumDec N T laws mat A readers hreaders f hin hout hfin j) g)))
  | _, _, _ => (0, some none)

theorem valSum₀_mem {u v : List (Fin n)} (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms readers e) (hn : Narrow N e) :
    valSum₀ T laws mat A readers hreaders f hin hout e ℓ ∈ valSumSet₀ N T laws mat A readers hreaders f hin hout :=
  ⟨u, v, e, ℓ, (narrow_words N e hn).1, (narrow_words N e hn).2, rfl⟩

theorem finStackStep_push (dflt : α') (δ' : β' × (α' × α') → Fin 3 × Option α') (st : List α') (b : β') (x : α')
    (h : δ' (b, (st.getD 0 dflt, st.getD 1 dflt)) = (0, some x)) : finStackStep dflt δ' st b = x :: st := by
  simp only [finStackStep]
  rw [h]
  rfl

theorem sumEnt_spec {s : ValSum T} (hs : s ∈ valSumSet₀ N T laws mat A readers hreaders f hin hout) :
    ∃ i, sumEnt N T laws mat A readers hreaders f hin hout hfin (d := d) s = some (Sum.inl i) ∧
      sumDec N T laws mat A readers hreaders f hin hout hfin i = s := by
  obtain ⟨i, h1, h2⟩ := sumEnc_spec N T laws mat A readers hreaders f hin hout hfin hs
  exact ⟨i, by simp [sumEnt, h1], h2⟩

variable {T laws mat A readers hreaders f hin hout code hr hfin}

/-- **The machine of the summaries computes the summary**: read backwards, the nodes of a short expression paired with
the code of a labelling push the stack letter of its summary. -/
theorem foldl_sumStep_rev (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ {u v : List (Fin n)} (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms readers e), Narrow N e →
      ∀ (rest : List (NTok n S₀.coupons N × Fin d)) (st : List (SEnt N T laws mat A readers hreaders f hin hout hfin (d := d))),
        (((preN N e).zip (Expr.encode code hr e ℓ)).reverse ++ rest).foldl
            (finStackStep none (sumDelta N T laws mat A readers hreaders f hin hout code hfin)) st =
          rest.foldl (finStackStep none (sumDelta N T laws mat A readers hreaders f hin hout code hfin))
            (sumEnt N T laws mat A readers hreaders f hin hout hfin (valSum₀ T laws mat A readers hreaders f hin hout e ℓ) :: st)
  | _, _, .coupon k, g, _, rest, st => by
      simp only [preN, Expr.encode, List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.singleton_append, List.foldl_cons]
      congr 1
      refine finStackStep_push _ _ _ _ _ ?_
      simp [sumDelta, Expr.decodePerm_code]
  | _, _, .id w, g, hn, rest, st => by
      have hw : w.length ≤ N := hn
      simp only [preN, Expr.encode, List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.singleton_append, List.foldl_cons]
      congr 1
      refine finStackStep_push _ _ _ _ _ ?_
      simp [sumDelta, Expr.decodePerm_code, idTok, hw]
  | _, _, .read a, ℓ, hn, rest, st => by
      simp only [preN, Expr.encode, List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.singleton_append, List.foldl_cons, List.append_assoc]
      congr 1
      have hl : (Expr.readerLetter hr ℓ.2).val < readers a := by simp [Expr.readerLetter]
      have h1 : finStackStep none (sumDelta N T laws mat A readers hreaders f hin hout code hfin) st
          (NTok.rslot, Expr.readerLetter hr ℓ.2) = some (Sum.inr (Expr.readerLetter hr ℓ.2)) :: st :=
        finStackStep_push none _ st _ _ (by simp [sumDelta])
      rw [h1]
      have hℓ : ((ℓ.1, ⟨(Expr.readerLetter hr ℓ.2).val, hl⟩) : R.Perms × Fin (readers a)) = ℓ :=
        Prod.ext rfl (Fin.ext (by simp [Expr.readerLetter]))
      have h2 : sumDelta N T laws mat A readers hreaders f hin hout code hfin
          ((NTok.read a, code ℓ.1), ((some (Sum.inr (Expr.readerLetter hr ℓ.2)) :: st).getD 0 none,
            (some (Sum.inr (Expr.readerLetter hr ℓ.2)) :: st).getD 1 none)) =
          (1, some (sumEnt N T laws mat A readers hreaders f hin hout hfin
            (valSum₀ T laws mat A readers hreaders f hin hout (Expr.read (S := S₀) a) ℓ))) := by
        simp only [List.getD_cons_zero, sumDelta, Expr.decodePerm_code]
        rw [dif_pos hl, hℓ]
      simp only [finStackStep]
      rw [h2]
      simp [pushOf]
  | _, _, .comp (u := u) (v := v) (w := w) fe ge, ℓ, hn, rest, st => by
      obtain ⟨-, -, hf, hg⟩ := hn
      have hlen : (preN N fe).length = (Expr.encode code hr fe ℓ.2.1).length := by
        rw [length_preN, Expr.length_encode]
      simp only [preN, Expr.encode, List.zip_cons_cons, List.zip_append hlen, List.reverse_cons,
        List.reverse_append, List.append_assoc, List.singleton_append]
      rw [foldl_sumStep_rev hA hT ge ℓ.2.2 hg, foldl_sumStep_rev hA hT fe ℓ.2.1 hf, List.foldl_cons]
      congr 1
      obtain ⟨i, hi, hdi⟩ := sumEnt_spec N T laws mat A readers hreaders f hin hout hfin (d := d)
        (valSum₀_mem N T laws mat A readers hreaders f hin hout fe ℓ.2.1 hf)
      obtain ⟨j, hj, hdj⟩ := sumEnt_spec N T laws mat A readers hreaders f hin hout hfin (d := d)
        (valSum₀_mem N T laws mat A readers hreaders f hin hout ge ℓ.2.2 hg)
      simp only [finStackStep, List.getD_cons_zero, List.getD_cons_succ, hi, hj, sumDelta,
        Expr.decodePerm_code, pushOf, Option.toList_some, List.singleton_append]
      rw [hdi, hdj]
      try simp only [List.drop_succ_cons, List.drop_zero]
      congr 1
      exact congrArg _ (valComb_valSum hA _ _ _ _ _)
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') fe ge, ℓ, hn, rest, st => by
      obtain ⟨-, -, hf, hg⟩ := hn
      have hlen : (preN N fe).length = (Expr.encode code hr fe ℓ.2.1).length := by
        rw [length_preN, Expr.length_encode]
      simp only [preN, Expr.encode, List.zip_cons_cons, List.zip_append hlen, List.reverse_cons,
        List.reverse_append, List.append_assoc, List.singleton_append]
      rw [foldl_sumStep_rev hA hT ge ℓ.2.2 hg, foldl_sumStep_rev hA hT fe ℓ.2.1 hf, List.foldl_cons]
      congr 1
      obtain ⟨i, hi, hdi⟩ := sumEnt_spec N T laws mat A readers hreaders f hin hout hfin (d := d)
        (valSum₀_mem N T laws mat A readers hreaders f hin hout fe ℓ.2.1 hf)
      obtain ⟨j, hj, hdj⟩ := sumEnt_spec N T laws mat A readers hreaders f hin hout hfin (d := d)
        (valSum₀_mem N T laws mat A readers hreaders f hin hout ge ℓ.2.2 hg)
      simp only [finStackStep, List.getD_cons_zero, List.getD_cons_succ, hi, hj, sumDelta,
        Expr.decodePerm_code, pushOf, Option.toList_some, List.singleton_append]
      rw [hdi, hdj]
      try simp only [List.drop_succ_cons, List.drop_zero]
      congr 1
      exact congrArg _ (valTens_valSum hA hT _ _ _ _ _)

/-! ## The program of the answers -/

variable (T laws mat A readers hreaders f hin hout code hr hfin) [Fintype H] {nb : ℕ}
  (Good : ∀ {u v : List (Fin n)} (e : Expr S₀ u v), Expr.Labels R.Perms readers e → H → Fin nb → Prop)

/-- The encoding of the letters of the nodes. -/
abbrev ntokBits : BitEncoding (NTok n S₀.coupons N) := finiteTypeBitEncoding (NTok n S₀.coupons N)

/-- **The table of the answers**: at the code of a summary and the index of a right lift, a choice good at every short
expression with that summary. -/
def ansTable (x : SEnt N T laws mat A readers hreaders f hin hout hfin (d := d) × Option (Fin (Fintype.card H))) : ℕ :=
  match x with
  | (some (Sum.inl i), some j) =>
      if h : ∃ idx : Fin nb, ∀ (u v : List (Fin n)) (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms readers e) (ρ : H),
          Narrow N e → valSum₀ T laws mat A readers hreaders f hin hout e ℓ =
            sumDec N T laws mat A readers hreaders f hin hout hfin i → Fintype.equivFin H ρ = j → Good e ℓ ρ idx
      then (h.choose : ℕ) else 0
  | _ => 0

/-- **The program of the answers**: the nodes and the code of a labelling are paired, read backwards by the machine of
the summaries, and the table of the answers is read at the top letter and the index of a right lift. -/
def valFoldP : Program ((List (NTok n S₀.coupons N) × List (Fin d)) × ℕ) ℕ
    (prodBitEncoding (prodBitEncoding (listBitEncoding (ntokBits N (S₀ := S₀))) (listBitEncoding (finBitEncoding d)))
      NB) NB :=
  let PE := prodBitEncoding (ntokBits N (S₀ := S₀)) (finBitEncoding d)
  let EE := stkBits (α := SEnt N T laws mat A readers hreaders f hin hout hfin (d := d))
  let I := prodBitEncoding (prodBitEncoding (listBitEncoding (ntokBits N (S₀ := S₀)))
    (listBitEncoding (finBitEncoding d))) NB
  let pairs : Program _ (List (NTok n S₀.coupons N × Fin d)) I (listBitEncoding PE) :=
    (zipFramedListsWithDefault (ntokBits N (S₀ := S₀)) (finBitEncoding d) (code 1)).comp (projectFirst _ _)
  let rev : Program _ _ I (listBitEncoding PE) := (reverseFramedList PE).comp pairs
  let st : Program _ (List (SEnt N T laws mat A readers hreaders f hin hout hfin (d := d))) I (listBitEncoding EE) :=
    (finStackP PE none (sumDelta N T laws mat A readers hreaders f hin hout code hfin)).comp
      ((constant I (listBitEncoding EE) []).fanout rev)
  let top : Program _ _ I EE := (selectFramedListGetD EE none).comp ((constant I NB 0).fanout st)
  let r : Program _ _ I (finiteTypeBitEncoding (Option (Fin (Fintype.card H)))) :=
    (truncNatP (Fintype.card H)).comp (projectSecond _ _)
  (ofFiniteDomain (prodBitEncoding EE (finiteTypeBitEncoding (Option (Fin (Fintype.card H))))) NB
    (ansTable N T laws mat A readers hreaders f hin hout hfin Good)).comp (top.fanout r)

variable {T laws mat A readers hreaders f hin hout code hr hfin Good}

/-- **The program of the answers gives a good choice** at every short expression, labelling and right lift, when
every short expression has a good choice and good choices depend on the summary only. -/
theorem valFoldP_spec (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hgood : ∀ {u v : List (Fin n)} (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms readers e) (ρ : H), Narrow N e →
      ∃ idx, Good e ℓ ρ idx)
    (hdet : ∀ {u v : List (Fin n)} (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms readers e) {u' v' : List (Fin n)}
      (e' : Expr S₀ u' v') (ℓ' : Expr.Labels R.Perms readers e') (ρ : H) (idx : Fin nb),
      valSum₀ T laws mat A readers hreaders f hin hout e ℓ = valSum₀ T laws mat A readers hreaders f hin hout e' ℓ' →
        Good e ℓ ρ idx → Good e' ℓ' ρ idx)
    {u v : List (Fin n)} (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms readers e) (ρ : H) (hn : Narrow N e) :
    ∃ h : (valFoldP N T laws mat A readers hreaders f hin hout code hfin Good).run
        ((preN N e, Expr.encode code hr e ℓ), (Fintype.equivFin H ρ : ℕ)) < nb, Good e ℓ ρ ⟨_, h⟩ := by
  have hlen : (preN N e).length = (Expr.encode code hr e ℓ).length := by rw [length_preN, Expr.length_encode]
  have hfold := foldl_sumStep_rev N (f := f) (hin := hin) (hout := hout) (code := code) (hr := hr) (hfin := hfin)
    hA hT e ℓ hn [] []
  rw [List.append_nil] at hfold
  obtain ⟨i, hi, hdi⟩ := sumEnt_spec N T laws mat A readers hreaders f hin hout hfin (d := d)
    (valSum₀_mem N T laws mat A readers hreaders f hin hout e ℓ hn)
  have hrun : (valFoldP N T laws mat A readers hreaders f hin hout code hfin Good).run
      ((preN N e, Expr.encode code hr e ℓ), (Fintype.equivFin H ρ : ℕ)) =
      ansTable N T laws mat A readers hreaders f hin hout hfin (d := d) Good
        (some (Sum.inl i), some (Fintype.equivFin H ρ)) := by
    simp only [valFoldP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
      zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ hlen, reverseFramedList_run, finStackP_run,
      selectFramedListGetD_run, ofFiniteDomain_run, truncNatP_run _ _ (Fintype.equivFin H ρ).isLt]
    rw [hfold]
    simp [hi]
  have hex : ∃ idx : Fin nb, ∀ (u' v' : List (Fin n)) (e' : Expr S₀ u' v') (ℓ' : Expr.Labels R.Perms readers e')
      (ρ' : H), Narrow N e' → valSum₀ T laws mat A readers hreaders f hin hout e' ℓ' =
        sumDec N T laws mat A readers hreaders f hin hout hfin i → Fintype.equivFin H ρ' = Fintype.equivFin H ρ →
          Good e' ℓ' ρ' idx := by
    obtain ⟨idx, hidx⟩ := hgood e ℓ ρ hn
    refine ⟨idx, fun u' v' e' ℓ' ρ' _ hs hρ => ?_⟩
    obtain rfl := (Fintype.equivFin H).injective hρ
    exact hdet e ℓ e' ℓ' ρ' idx (hdi.symm.trans hs.symm) hidx
  rw [hrun]
  have hval : ansTable N T laws mat A readers hreaders f hin hout hfin (d := d) Good
      (some (Sum.inl i), some (Fintype.equivFin H ρ)) = (hex.choose : ℕ) := by
    simp only [ansTable]
    rw [dite_cond_eq_true (eq_true hex)]
  rw [hval]
  exact ⟨hex.choose.isLt, hex.choose_spec u v e ℓ ρ hn hdi.symm rfl⟩

end Summaries

end SymPlGH.Paper.Section14Record
