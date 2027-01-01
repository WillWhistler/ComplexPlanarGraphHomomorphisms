module

public import SymPlGH.Even.Direct.Route.RouteNodeRows
public import SymPlGH.Evaluation.Odd.Record.Row.RowShared
public import SymPlGH.Evaluation.Odd.Record.Row.RowUnions
public import SymPlGH.Evaluation.Odd.Record.VisibleTests

/-!
# The row supports of the nodes of the route at one column are preserved

For Lemma 14.36: the row supports and the fibres at a column are the supports of the port trace at that column in the
independent readings of the node (for an arrow, of the right trace of its squared map on the whole input, all
selections inserted, or equivalently of its bent positive test enclosed in the selected loop of `U`, the loop weight
being positive); with Lemma 14.35 (the loop transport to the reading block) and Lemma 14.21, read in the labelled frame
of Lemmas 14.24 and 14.36.

The kernel test of the bent probe of a node is enclosed first in the nested loops of its input word, whose readers sit
at the slots of the layer of readers of the probe, and then in the nested loops of a word of selected line letters
carrying the column to the reading block. The inner loops carry the column to the block that the selected input word
links to it, so the test reads the full row of the node at that column alone.

* `LiftedLetters.posOfReads`, `LiftedLetters.selectedAt_posOfReads`: the reader slots of a typed word read from the
  labels of a layer of readers; at the layer of a selected word they select that word, the slot of every letter being
  the slot of that letter in the word (`posOfReads_selReadsLabels_heq`, `posOfReads_selReadsLabels_eq_iff`);
* `LiftedLetters.commutingLegs_loop1S_of_read`, `LiftedLetters.commutingLegs_loopS_of_reads`: **the legs of the nested
  loops of a word at the slots of a layer of readers commute** when those of the layer and of the enclosed expression
  do: every reader of the loops sits at the lift of the reader of its letter in the layer;
* `LoopCaps.cons_columnKernelLabels`: the labels of the doubly enclosed kernel test are consistent;
* `LoopCaps.columnProbeRecord_ne_zero_iff`: the doubly enclosed kernel test is a transported test of the visible
  classes (`LoopCaps.loopTestE`), so its record is nonzero exactly when the kernel of the bent probe is nonzero at the
  block that the input word links to the column (`LoopCaps.loopTest_ne_zero_iff`); at the diagonal of a consistent
  labelling of the node this holds exactly when the full row of the node at the label and the twist `1` is nonzero at
  the column;
* `routeColumnProbe_support_preserved`, `routeColumnProbe_legs_ne_zero_iff`: the route forms;
* `routeRow_column_support_preserved`: **at a column reached at the lift of a node, the tuples at which the full row of
  the node at the label and the twist `1` is nonzero at that column form a preserved relation**, for a family of
  consistent labellings of the node whose legs commute with the operation and an input selection read from the tuple
  whose layer of readers has commuting legs, when the line letters are total lines.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn)
open scoped ComplexOrder

/-! ## Reader slots read from a layer of readers -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The reader slots of a typed word read from the labels of a layer of readers**: at every letter the slot of its
reader in the layer, numbered as the reader slots of its typed letter at its own left lift. -/
def posOfReads : ∀ (u : List (Fin n)) (l : H), Expr.Labels R.Perms readers (readsOn (S := S) u) →
    (i : Fin (T.word u l).length) → Fin (R.readerCount ((T.word u l).get i))
  | [], _, _ => fun i => i.elim0
  | a :: u, l, r => Fin.cons (α := fun i => Fin (R.readerCount ((T.word (a :: u) l).get i)))
      (Fin.cast (hreaders l a).symm r.2.1.2) (posOfReads u (T.σ a * l) r.2.2)

/-- **At the layer of readers of a selected word the reader slots select that word.** -/
theorem selectedAt_posOfReads (u : List (Fin n)) (l : H) (tu : TSel readers) (htu : tu.letters = u) :
    selectedAt (T.word u l) (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u tu htu)) =
      T.selWord readers hreaders tu l := by
  subst htu
  induction tu generalizing l with
  | nil => rfl
  | cons x rest ih =>
      obtain ⟨a, i⟩ := x
      exact (T.selectedAt_cons a (TSel.letters rest) l _).trans (congrArg₂ List.cons rfl (ih (T.σ a * l)))

/-- **The reader slot of a letter read from the layer of readers of a selected word is the slot of that letter.** -/
theorem posOfReads_selReadsLabels_heq : ∀ (tu : TSel readers) (l : H) (i : ℕ) (hi : i < tu.length)
    (hi' : i < (T.word tu.letters l).length),
    HEq (T.posOfReads hreaders tu.letters l (Expr.selReadsLabelsOn (S := S) tu.letters tu rfl) ⟨i, hi'⟩)
      (tu[i]'hi).2
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | ⟨a, s⟩ :: rest, l, 0, _, _ => by
      show HEq (Fin.cast (hreaders l a).symm s) s
      exact (Fin.heq_ext_iff (hreaders l a)).mpr rfl
  | ⟨a, s⟩ :: rest, l, k + 1, hi, hi' => by
      have hk : k < rest.length := by simpa using hi
      have hk' : k < (T.word (TSel.letters rest) (T.σ a * l)).length := by
        rw [T.length_word]
        simpa [TSel.letters] using hk
      show HEq (T.posOfReads hreaders (TSel.letters rest) (T.σ a * l) (Expr.selReadsLabels (S := S) rest) ⟨k, hk'⟩)
        (rest[k]'hk).2
      exact posOfReads_selReadsLabels_heq rest (T.σ a * l) k hk hk'

/-- **Two selected words with the same letters have the same slot at a letter exactly when the reader slots read from
their layers of readers agree there.** -/
theorem posOfReads_selReadsLabels_eq_iff {u : List (Fin n)} (l : H) {tu tu' : TSel readers} (h : tu.letters = u)
    (h' : tu'.letters = u) (i : Fin (T.word u l).length) :
    T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u tu h) i =
        T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u tu' h') i ↔
      tu[(i : ℕ)]? = tu'[(i : ℕ)]? := by
  have heqOn : ∀ (tw : TSel readers) (hw : tw.letters = u) (hi : (i : ℕ) < tw.length),
      HEq (T.posOfReads hreaders u l (Expr.selReadsLabelsOn (S := S) u tw hw) i) (tw[(i : ℕ)]'hi).2 := by
    intro tw hw hi
    subst hw
    exact T.posOfReads_selReadsLabels_heq hreaders tw l i hi i.isLt
  have hlenU : (T.word u l).length = u.length := T.length_word u l
  have hi : (i : ℕ) < tu.length := by
    have := congrArg List.length h
    simp only [TSel.letters, List.length_map] at this
    omega
  have hi₂ : (i : ℕ) < tu'.length := by
    have := congrArg List.length h'
    simp only [TSel.letters, List.length_map] at this
    omega
  have hl₁ : (tu[(i : ℕ)]'hi).1 = (tu'[(i : ℕ)]'hi₂).1 := by
    have e := congrArg (fun w => w[(i : ℕ)]?) (h.trans h'.symm)
    simp only [TSel.letters, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi₂,
      Option.map_some, Option.some.injEq] at e
    exact e
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi₂, Option.some.injEq]
  constructor
  · intro e
    exact Sigma.ext hl₁ (((heqOn tu h hi).symm.trans (heq_of_eq e)).trans (heqOn tu' h' hi₂))
  · intro e
    refine eq_of_heq ((heqOn tu h hi).trans (HEq.trans ?_ (heqOn tu' h' hi₂).symm))
    rw [e]

variable {laws : R.Laws} {q d : ℕ} (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (op : Fin q → Fin q → Fin q → Fin q) {N : ℕ} (D : (Fin N → Fin q) → Prop)

include hreaders in
/-- **The legs of the loop of a selected letter at a slot read from a reader commute** when those of the reader and
of the enclosed expression do: the cup, the cap and the identity carry constant labels, and the reader of the loop has
the slot of the reader, at the same lift. -/
theorem commutingLegs_loop1S_of_read (hmal : SymPlGH.IsMalTsev op) (K : LoopCaps R laws T S mat A) (ρ : H) (a : Fin n)
    (D₀ : Expr S [] []) (rd : (Fin N → Fin q) → Expr.Labels R.Perms readers (Expr.read (S := S) a))
    (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers D₀)
    (hrd : T.CommutingLegs CL code hr mat A op ρ (Expr.read a) D rd)
    (hD : T.CommutingLegs CL code hr mat A op (leftLift T.σ [a] ρ) D₀ D lab) :
    T.CommutingLegs CL code hr mat A op ρ (K.loop1S a D₀) D (fun z => K.loop1LS a (rd z).2 (lab z)) := by
  have hread : T.CommutingLegs CL code hr mat A op ρ (Expr.read a) D (fun z => ((1 : R.Perms), (rd z).2)) := by
    intro j hj hfree
    obtain ⟨B, hBc, hB⟩ := hrd j hj hfree
    have hj1 : j = 1 := by
      have h0 : j ≠ 0 := hfree
      change j < 2 at hj
      omega
    subst hj1
    exact ⟨B, hBc, hB⟩
  exact (T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
    ⟨T.commutingLegs_const hreaders CL code hr mat A op D hmal ρ _ _ _ (fun _ _ => rfl),
     (T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
      ⟨(T.commutingLegs_tensor_iff CL code hr mat A op D ρ _ _ _).mpr
        ⟨T.commutingLegs_id CL code hr mat A op D _ _ _,
         (T.commutingLegs_tensor_iff CL code hr mat A op D ρ _ _ _).mpr ⟨hD, hread⟩⟩,
       T.commutingLegs_const hreaders CL code hr mat A op D hmal ρ _ _ _ (fun _ _ => rfl)⟩⟩

include hreaders in
/-- **The legs of the nested selected loops of a word at the slots of a layer of readers commute** when those of the
layer, at the outer lift of the loops, and those of the enclosed expression, at the inner lift, do. -/
theorem commutingLegs_loopS_of_reads (hmal : SymPlGH.IsMalTsev op) (K : LoopCaps R laws T S mat A) :
    ∀ (u : List (Fin n)) (ρ l : H), leftLift T.σ u ρ = l →
      ∀ (r : (Fin N → Fin q) → Expr.Labels R.Perms readers (readsOn (S := S) u)) (D₀ : Expr S [] [])
        (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers D₀),
        T.CommutingLegs CL code hr mat A op ρ (readsOn u) D r →
        T.CommutingLegs CL code hr mat A op l D₀ D lab →
          T.CommutingLegs CL code hr mat A op ρ (K.loopS u D₀) D
            (fun z => K.loopLS hreaders u l (T.posOfReads hreaders u l (r z)) (lab z))
  | [], ρ, l, hl, _, _, _, _, h => by
      rw [leftLift_nil] at hl
      subst hl
      exact h
  | a :: u, ρ, l, hl, r, D₀, lab, hrs, h => by
      have hl' : leftLift T.σ u ρ = T.σ a * l := by
        rw [← hl, ← T.σ_mul_leftLift_cons a u ρ]
      have hl1 : leftLift T.σ [a] (T.σ a * l) = l := by
        simp [leftLift]
      have hrs' : T.CommutingLegs CL code hr mat A op ρ (Expr.tensor (Expr.read (S := S) a) (readsOn (S := S) u)) D
          r := hrs
      obtain ⟨hra, hru⟩ := (T.commutingLegs_tensor_iff CL code hr mat A op D ρ (Expr.read a) (readsOn u) r).mp hrs'
      rw [hl'] at hra
      exact commutingLegs_loopS_of_reads hmal K u ρ (T.σ a * l) hl' (fun z => (r z).2.2) (K.loop1S a D₀) _ hru
        (T.commutingLegs_loop1S_of_read hreaders CL code hr mat A op D hmal K (T.σ a * l) a D₀ (fun z => (r z).2.1)
          lab hra (by rw [hl1]; exact h))

end LiftedLetters

/-! ## The kernel test enclosed in the loops of the input word and of a word over the reading block -/

namespace LoopCaps

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  (Mr : LiftMirrors R T.dim S mat)

/-- **The labels of the kernel test at two consistent readings enclosed in two words of loops are consistent** after
the masked edges are reversed. -/
theorem cons_columnKernelLabels (hA : TwistLaws R A act) (U : List (Fin n))
    (posU : (i : Fin (T.word U (leftLift T.σ U 1)).length) →
      Fin (R.readerCount ((T.word U (leftLift T.σ U 1)).get i)))
    (u : List (Fin n))
    (pos : (i : Fin (T.word u (leftLift T.σ u (leftLift T.σ U 1))).length) →
      Fin (R.readerCount ((T.word u (leftLift T.σ u (leftLift T.σ U 1))).get i)))
    {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P) (μ lam : Expr.Labels R.Perms readers P)
    (hμ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
      (leftLift T.σ u (leftLift T.σ U 1)) P μ)
    (hlam : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
      (leftLift T.σ u (leftLift T.σ U 1)) P lam) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1
      (K.loopS U (K.loopS u (Mr.kernelE P h)))
      (Expr.twInvAt T.σ act 1 (K.loopS U (K.loopS u (Mr.kernelE P h)))
        (loopM U (K.loopS u (Mr.kernelE P h)) (loopM u (Mr.kernelE P h) (Mr.kernelMask P h)))
        (K.loopLS hreaders U (leftLift T.σ U 1) posU
          (K.loopLS hreaders u (leftLift T.σ u (leftLift T.σ U 1)) pos
            (Mr.kernelLabels T.σ act (leftLift T.σ u (leftLift T.σ U 1)) P h μ lam)))) := by
  have htop : Expr.top (K.loopS u (Mr.kernelE P h))
      (Expr.twInvAt T.σ act (leftLift T.σ U 1) (K.loopS u (Mr.kernelE P h))
        (loopM u (Mr.kernelE P h) (Mr.kernelMask P h))
        (K.loopLS hreaders u (leftLift T.σ u (leftLift T.σ U 1)) pos
          (Mr.kernelLabels T.σ act (leftLift T.σ u (leftLift T.σ U 1)) P h μ lam))) = 1 := by
    rw [K.twInvAt_loopS u _ pos (leftLift T.σ U 1) (Mr.kernelE P h) (Mr.kernelMask P h)]
    refine K.top_loopLS u _ pos _ ?_
    rw [T.twInvAt_kernelLabels Mr]
    exact T.top_kernelLabels (laws := laws) Mr hA _ P h μ lam
  rw [K.twInvAt_loopS U (leftLift T.σ U 1) posU 1 _ _]
  exact K.cons_loopLS hA U 1 _ rfl posU _ _ (K.cons_loopKernelLabels Mr hA u (leftLift T.σ U 1) pos P h μ lam hμ hlam)
    htop

/-- **The record of the loop-enclosed bent probe of a node at one column** (Lemma 14.36): the kernel test of
the bent probe at the diagonal of a consistent labelling of the node, enclosed in the loops of its input word at the
slots of its layer of readers and then in the loops of a word of selected line letters carrying the column `col` to
the reading block, has a nonzero record exactly when the full row of the node at the label and the twist `1` is
nonzero at `col`, when the line letters are total lines (Lemma 14.21: the selected input word is then a bijection of
the
blocks, `LiftedLetters.TotalLines.exists_perm_selWord`). -/
theorem columnProbeRecord_ne_zero_iff {M : MoritaLines R laws} (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
    (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers} (U : List (Fin n))
    (posU : (i : Fin (T.word U (leftLift T.σ U 1)).length) →
      Fin (R.readerCount ((T.word U (leftLift T.σ U 1)).get i)))
    (hline : ∀ x ∈ T.word U (leftLift T.σ U 1), M.isLine x) {col : Fin M.blocks}
    (hcol : M.leftOf (selectedAt (T.word U (leftLift T.σ U 1)) posU) M.readingBlock = some col)
    (w : List (Fin n)) {v : List (Fin n)} (tu : TSel readers) (htu : tu.letters = dualRev K.dual w)
    (e : Expr S (dualRev K.dual w) v)
    (h : Mr.Good (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)))
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE w)) (hν : Expr.IsOnes _ ν)
    (ℓ : Expr.Labels R.Perms readers e) {ρ : H} (hρ : leftLift T.σ U 1 = ρ)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev K.dual w) ρ) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev K.dual w) ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1)
    (hlu : ∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ (dualRev K.dual w) ρ), M.isLine x.1)
    {dual : Fin n → Fin n} (hL : T.TotalLines M dual) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders)
        (K.loopS U (K.loopS (dualRev K.dual w)
          (Mr.kernelE (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h)))
        (Expr.twInvAt T.σ act 1
          (K.loopS U (K.loopS (dualRev K.dual w)
            (Mr.kernelE (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h)))
          (loopM U (K.loopS (dualRev K.dual w)
              (Mr.kernelE (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h))
            (loopM (dualRev K.dual w)
              (Mr.kernelE (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h)
              (Mr.kernelMask (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h)))
          (K.loopLS hreaders U (leftLift T.σ U 1) posU
            (K.loopLS hreaders (dualRev K.dual w) (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1))
              (T.posOfReads hreaders (dualRev K.dual w) (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1))
                (Expr.selReadsLabelsOn (S := S) _ tu htu))
              (Mr.kernelLabels T.σ act (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1))
                (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h
                (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ))
                (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ)))))) ≠
        0 ↔
      WL.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1 tu _ htu ev col ≠ 0 := by
  subst hρ
  have hlu' : ∀ x ∈ T.word (dualRev K.dual w) (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1)), M.isLine x := by
    intro x hx
    rw [← T.letters_selWord readers hreaders tu _ htu] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hlu y hy
  have htopK : Expr.top (Mr.kernelE (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h)
      (Expr.twInvAt T.σ act (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1))
        (Mr.kernelE (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h)
        (Mr.kernelMask (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h)
        (Mr.kernelLabels T.σ act (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1))
          (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h
          (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ))
          (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ)))) = 1 := by
    rw [T.twInvAt_kernelLabels Mr]
    exact T.top_kernelLabels (laws := laws) Mr hA _ _ h _ _
  have hcoord : ∀ b, twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M b
      (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1))
      (Mr.kernelE (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h)
      (Expr.twInvAt T.σ act (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1))
        (Mr.kernelE (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h)
        (Mr.kernelMask (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h)
        (Mr.kernelLabels T.σ act (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1))
          (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e)) h
          (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ))
          (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ)))) =
      twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M
        (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1)) b
        (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e))
        (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ))
        (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ)) :=
    fun b => T.kernelE_coord Mr hA hT M _ b _ h _ _
  rw [K.twInvAt_loopS U (leftLift T.σ U 1) posU 1 _ _, K.twInvAt_loopS (dualRev K.dual w) _ _ (leftLift T.σ U 1) _ _,
    K.loopTest_ne_zero_iff hreaders M hA hT U (dualRev K.dual w) posU hline hcol hlu' _ _ htopK _,
    T.selectedAt_posOfReads hreaders _ _ tu htu]
  simp only [hcoord]
  have key : ∀ ρ₀ : H, leftLift T.σ w (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1)) = ρ₀ →
      ∀ (hc₀ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ₀ e ℓ)
        (ev₀ : (T.outSelL readers hreaders couponOutL ρ₀ e ℓ
          (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev K.dual w) ρ₀) tu)).letters = v),
        (∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ₀ e ℓ
          (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev K.dual w) ρ₀) tu)) (leftLift T.σ v ρ₀),
            M.isLine x.1) →
        (∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ (dualRev K.dual w) ρ₀), M.isLine x.1) → ∀ b,
        (twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M
            (leftLift T.σ (dualRev K.dual w) (leftLift T.σ U 1)) b
            (Expr.bentProbe K.dual K.cupE w (Expr.comp (readsOn (dualRev K.dual w)) e))
            (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ))
            (Expr.bentProbeLabels K.dual K.cupE w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ)) ≠ 0 ↔
          ∃ c, M.leftOf (T.selWord readers hreaders tu (leftLift T.σ (dualRev K.dual w) ρ₀)) c = some b ∧
            WL.fullRowOfL T readers hreaders mat A hsize ρ₀ e ℓ 1 1 tu _ htu ev₀ c ≠ 0) := by
    intro ρ₀ e₀
    subst e₀
    intro hc₀ ev₀ hl₀ hlu₀ b
    exact ((twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M hA
      (T.rightLin_liftedReader laws readers hreaders) _ b _).gram_ne_zero_iff _).symm.trans
        (WL.twGramAt_bentProbe_ne_zero_iff T readers hreaders hsize hA hT hR K.dual K.cupE K.forcedBy_cupE
          K.untwisted_cupE K.dim_dual K.value_cupE w tu htu e _ ν hν ℓ hc₀ hs ev₀ hl₀ hlu₀ b)
  have hbent := leftLift_bent T.σ K.dual K.sigma_dual w (leftLift T.σ U 1)
  constructor
  · rintro ⟨b, hb, hk⟩
    obtain ⟨c, hcb, hrow⟩ := (key _ hbent hc ev hl hlu b).mp hk
    obtain ⟨ein, hein⟩ := hL.exists_perm_selWord readers hreaders tu _ hlu
    rw [hein] at hcb hb
    obtain rfl := ein.injective (Option.some.inj (hcb.trans hb.symm))
    exact hrow
  · intro hrow
    obtain ⟨b, hb, -⟩ := (WL.fullRowOfL_ne_zero_iff T readers hreaders hsize hA hT hR _ e ℓ hc hs 1 1 tu htu ev hl
      col).mp hrow
    rw [mul_one] at hb
    exact ⟨b, hb, (key _ hbent hc ev hl hlu b).mpr ⟨col, hb, hrow⟩⟩

end LoopCaps

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (bentProbe bentProbeLabels selReadsLabelsOn IsOnes)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (laws₀ : (C₀.datum f conj).Laws)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)

/-- **The column probe of a node of the route** (Lemma 14.36): the kernel test of its bent probe enclosed in
the nested loops of its input word and then in those of the word `U`. -/
abbrev routeColumnProbeE (U w : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))}
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) (dualRev K.dual w) v) :
    SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] [] :=
  K.loopS U
    (K.loopS (dualRev K.dual w) (routeKernelE C f conj s C₀ laws₀ (routeProbeState C f conj s laws C₀ A K w eN)))

/-- **The mask of the column probe**: the mirrors of the kernel test. -/
abbrev routeColumnProbeMask (U w : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))}
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) (dualRev K.dual w) v) : ℕ → Bool :=
  loopM U (K.loopS (dualRev K.dual w) (routeKernelE C f conj s C₀ laws₀ (routeProbeState C f conj s laws C₀ A K w eN)))
    (loopM (dualRev K.dual w) (routeKernelE C f conj s C₀ laws₀ (routeProbeState C f conj s laws C₀ A K w eN))
      ((routeMirrors C f conj s C₀ laws₀).kernelMask (routeProbeState C f conj s laws C₀ A K w eN)
        (routeMirrors_good C f conj s C₀ laws₀ _)))

/-- **The labels of the column probe at a labelling of the node**: the reader slots `posU` of the outer word, the
slots of the layer of readers of the probe at the loops of the input word, the kernel test at the diagonal of the
labels of the bent probe, with the labels `ν` at the cups. -/
abbrev routeColumnProbeLabels (U : List (Fin (2 * names.length)))
    (posU : (i : Fin ((routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1)).get i)))
    (w : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))} (tu : TSel readers)
    (htu : tu.letters = dualRev K.dual w)
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) (dualRev K.dual w) v)
    (ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE w))
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
      (routeColumnProbeE C f conj s laws C₀ laws₀ A K U w eN) :=
  K.loopLS hreaders U (leftLift (routeLifted C f conj s).σ U 1) posU
    (K.loopLS hreaders (dualRev K.dual w)
      (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) (leftLift (routeLifted C f conj s).σ U 1))
      ((routeLifted C f conj s).posOfReads hreaders (dualRev K.dual w)
        (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) (leftLift (routeLifted C f conj s).σ U 1))
        (selReadsLabelsOn (S := routeSignatureM C₀ f conj) _ tu htu))
      ((routeMirrors C f conj s C₀ laws₀).kernelLabels (routeLifted C f conj s).σ act
        (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) (leftLift (routeLifted C f conj s).σ U 1))
        (routeProbeState C f conj s laws C₀ A K w eN) (routeMirrors_good C f conj s C₀ laws₀ _)
        (bentProbeLabels K.dual K.cupE w _ ν
          (SymPlGH.Evaluation.Odd.Record.Expr.top eN ℓ, selReadsLabelsOn _ tu htu, ℓ))
        (bentProbeLabels K.dual K.cupE w _ ν
          (SymPlGH.Evaluation.Odd.Record.Expr.top eN ℓ, selReadsLabelsOn _ tu htu, ℓ))))

/-- **The support of the column probe of a node of the route is preserved** (Lemma 14.36): on a preserved
domain, at a family of labellings of the node consistent at its lift `ρ`, the right end of the word `U`, and an input
selection read from the tuple, when the legs of the labellings and those of the layer of readers at the input
selection commute with the operation. -/
theorem routeColumnProbe_support_preserved (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {op : Fin q → Fin q → Fin q → Fin q} (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (U : List (Fin (2 * names.length)))
    (posU : (i : Fin ((routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1)).get i)))
    {ρ : Equiv.Perm R} (hρ : leftLift (routeLifted C f conj s).σ U 1 = ρ)
    (w : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))} {N : ℕ}
    (tu : (Fin N → Fin q) → TSel readers) (htu : ∀ z, (tu z).letters = dualRev K.dual w)
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) (dualRev K.dual w) v)
    (ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE w))
    (hν : SymPlGH.Evaluation.Odd.Record.Expr.IsOnes _ ν) (D : (Fin N → Fin q) → Prop)
    (hD : PreservesRelation op D)
    (ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN)
    (hcons : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ eN
        (ℓ₀ z))
    (hcomm : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op ρ eN D ℓ₀)
    (hreads : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op ρ
      (readsOn (S := routeSignatureM C₀ f conj) (dualRev K.dual w)) D
      (fun z => SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (dualRev K.dual w) (tu z) (htu z))) :
    PreservesRelation op (fun z => D z ∧
      routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
        (routeColumnProbeE C f conj s laws C₀ laws₀ A K U w eN)
        (routeColumnProbeMask C f conj s laws C₀ laws₀ A K U w eN)
        (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
          (routeColumnProbeE C f conj s laws C₀ laws₀ A K U w eN)
          (routeColumnProbeLabels C f conj s laws C₀ laws₀ A act readers hreaders K U posU w (tu z) (htu z) eN ν
            (ℓ₀ z))) ≠ 0) := by
  subst hρ
  have hb : leftLift (routeLifted C f conj s).σ w (leftLift (routeLifted C f conj s).σ (dualRev K.dual w)
      (leftLift (routeLifted C f conj s).σ U 1)) = leftLift (routeLifted C f conj s).σ U 1 :=
    leftLift_bent _ K.dual K.sigma_dual w _
  have hcons' : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers
        (leftLift (routeLifted C f conj s).σ w (leftLift (routeLifted C f conj s).σ (dualRev K.dual w)
          (leftLift (routeLifted C f conj s).σ U 1))) eN (ℓ₀ z) := by
    intro z hz
    rw [hb]
    exact hcons z hz
  have hcomm' : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op
      (leftLift (routeLifted C f conj s).σ w (leftLift (routeLifted C f conj s).σ (dualRev K.dual w)
        (leftLift (routeLifted C f conj s).σ U 1))) eN D ℓ₀ := by
    rw [hb]
    exact hcomm
  have hreads' : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op
      (leftLift (routeLifted C f conj s).σ w (leftLift (routeLifted C f conj s).σ (dualRev K.dual w)
        (leftLift (routeLifted C f conj s).σ U 1)))
      (readsOn (S := routeSignatureM C₀ f conj) (dualRev K.dual w)) D
      (fun z => SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (dualRev K.dual w) (tu z) (htu z)) := by
    rw [hb]
    exact hreads
  have hP := (routeLifted C f conj s).commutingLegs_probeLabels_of_readers hreaders CL code hr (routeMatM C₀ f conj) A
    op D hmal K.dual K.cupE w tu htu eN _ ν ℓ₀ hreads' hcomm'
  have hK := (routeLifted C f conj s).commutingLegs_kernel CL code hr (routeMatM C₀ f conj) A op D hA
    (routeMirrors C f conj s C₀ laws₀) _ _ (routeMirrors_good C f conj s C₀ laws₀ _) _ _ hP hP
  have hI := (routeLifted C f conj s).commutingLegs_loopS_of_reads hreaders CL code hr (routeMatM C₀ f conj) A op D
    hmal K (dualRev K.dual w) _ _ rfl _ _ _ hreads hK
  have hL := (routeLifted C f conj s).commutingLegs_loopS hreaders CL code hr (routeMatM C₀ f conj) A op D hmal K U 1
    _ rfl posU _ _ hI
  exact routeClosed_support_preserved_rigid C f conj s laws CL C₀ A act readers hreaders code hr hA hT mate hf₀ hf φ
    hφ H hrd hfam _ _ D hD _
    (fun z hz => K.cons_columnKernelLabels (routeMirrors C f conj s C₀ laws₀) hA U posU (dualRev K.dual w) _ _ _ _ _
      ((routeLifted C f conj s).cons_probeLabels hA K.dual K.cupE w (tu z) (htu z) eN _ ν hν _ (hcons' z hz))
      ((routeLifted C f conj s).cons_probeLabels hA K.dual K.cupE w (tu z) (htu z) eN _ ν hν _ (hcons' z hz)))
    (closedLegsCombine_of_commutingLegs C f conj s laws CL C₀ A readers hreaders code hr _ D hD _ hL)

/-- **The record of the column probe of a node of the route at the leg tuple of its labels** (Lemma 14.36): at
a consistent labelling of the node it is nonzero exactly when the full row of the node at the label `1` and the twist
`1` is nonzero at the column that the word `U` carries to the reading block. -/
theorem routeColumnProbe_legs_ne_zero_iff {M : MoritaLines (C.datum f conj) laws} (WL : WordLines M)
    (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    (U : List (Fin (2 * names.length)))
    (posU : (i : Fin ((routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1)).get i)))
    (hline : ∀ x ∈ (routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1), M.isLine x)
    {col : Fin M.blocks}
    (hcol : M.leftOf (selectedAt ((routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1)) posU)
      M.readingBlock = some col)
    {ρ : Equiv.Perm R} (hρ : leftLift (routeLifted C f conj s).σ U 1 = ρ)
    (w : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))} (tu : TSel readers)
    (htu : tu.letters = dualRev K.dual w)
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) (dualRev K.dual w) v)
    (ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE w))
    (hν : IsOnes _ ν) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN)
    (hc : (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ eN ℓ)
    (hs : (routeLifted C f conj s).KeepsSelL readers hreaders couponOutL laws (routeMatM C₀ f conj) A act eN)
    (ev : ((routeLifted C f conj s).outSelL readers hreaders couponOutL ρ eN ℓ
      ((routeLifted C f conj s).moveSel readers hreaders 1 (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) ρ)
        tu)).letters = v)
    (hl : ∀ x ∈ (routeLifted C f conj s).selWord readers hreaders ((routeLifted C f conj s).outSelL readers hreaders
      couponOutL ρ eN ℓ ((routeLifted C f conj s).moveSel readers hreaders 1
        (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) ρ) tu)) (leftLift (routeLifted C f conj s).σ v ρ),
        M.isLine x.1)
    (hlu : ∀ x ∈ (routeLifted C f conj s).selWord readers hreaders tu
      (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) ρ), M.isLine x.1)
    {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual) :
    routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
        (routeColumnProbeE C f conj s laws C₀ laws₀ A K U w eN)
        (routeColumnProbeMask C f conj s laws C₀ laws₀ A K U w eN)
        (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
          (routeColumnProbeE C f conj s laws C₀ laws₀ A K U w eN)
          (routeColumnProbeLabels C f conj s laws C₀ laws₀ A act readers hreaders K U posU w tu htu eN ν ℓ)) ≠ 0 ↔
      WL.fullRowOfL (routeLifted C f conj s) readers hreaders (routeMatM C₀ f conj) A hsize ρ eN ℓ 1 1 tu _ htu ev col ≠
        0 := by
  rw [routeClosedRecord_legs]
  exact K.columnProbeRecord_ne_zero_iff (routeMirrors C f conj s C₀ laws₀) WL hsize hA hT hR U posU hline hcol w tu
    htu eN (routeMirrors_good C f conj s C₀ laws₀ _) ν hν ℓ hρ hc hs ev hl hlu hL

include laws₀ in
/-- **The row supports of a node of the route at a column are preserved** (Lemmas 14.24 and 14.36):
on a preserved domain, at a column reached at the lift `ρ` of the node, at a family of labellings of the node
consistent at `ρ` with commuting legs and an input selection read from the tuple whose layer of readers has commuting
legs, the line letters being total lines, the tuples at which the full row of the node at the label and the twist `1`
is nonzero at the column are preserved by every Mal'tsev operation preserving the supports of the members of the family
of the labelled frame. -/
theorem routeRow_column_support_preserved {M : MoritaLines (C.datum f conj) laws} (WL : WordLines M)
    (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {op : Fin q → Fin q → Fin q → Fin q} (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    {ρ : Equiv.Perm R} {col : Fin M.blocks} (hreach : (routeLifted C f conj s).Reached M ρ col)
    (w : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))} {N : ℕ}
    (tu : (Fin N → Fin q) → TSel readers) (htu : ∀ z, (tu z).letters = dualRev K.dual w)
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) (dualRev K.dual w) v)
    (ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE w))
    (hν : SymPlGH.Evaluation.Odd.Record.Expr.IsOnes _ ν)
    (hs : (routeLifted C f conj s).KeepsSelL readers hreaders couponOutL laws (routeMatM C₀ f conj) A act eN)
    (D : (Fin N → Fin q) → Prop) (hD : PreservesRelation op D)
    (ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN)
    (hcons : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ eN
        (ℓ₀ z))
    (hcomm : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op ρ eN D ℓ₀)
    (hreads : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op ρ
      (readsOn (S := routeSignatureM C₀ f conj) (dualRev K.dual w)) D
      (fun z => SymPlGH.Evaluation.Odd.Record.Expr.selReadsLabelsOn (dualRev K.dual w) (tu z) (htu z)))
    (ev : ∀ z, ((routeLifted C f conj s).outSelL readers hreaders couponOutL ρ eN (ℓ₀ z)
      ((routeLifted C f conj s).moveSel readers hreaders 1 (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) ρ)
        (tu z))).letters = v)
    (hl : ∀ z, D z → ∀ x ∈ (routeLifted C f conj s).selWord readers hreaders
      ((routeLifted C f conj s).outSelL readers hreaders couponOutL ρ eN (ℓ₀ z)
        ((routeLifted C f conj s).moveSel readers hreaders 1 (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) ρ)
          (tu z))) (leftLift (routeLifted C f conj s).σ v ρ), M.isLine x.1)
    (hlu : ∀ z, D z → ∀ x ∈ (routeLifted C f conj s).selWord readers hreaders (tu z)
      (leftLift (routeLifted C f conj s).σ (dualRev K.dual w) ρ), M.isLine x.1)
    {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual) :
    PreservesRelation op (fun z => D z ∧
      WL.fullRowOfL (routeLifted C f conj s) readers hreaders (routeMatM C₀ f conj) A hsize ρ eN (ℓ₀ z) 1 1 (tu z) _
        (htu z) (ev z) col ≠ 0) := by
  obtain ⟨U, posU, hUρ, hline, hcol⟩ := hreach
  have hP := routeColumnProbe_support_preserved C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA hT
    mate hf₀ hf φ hφ H hrd hmal hfam U posU hUρ w tu htu eN ν hν D hD ℓ₀ hcons hcomm hreads
  have key : (fun z => D z ∧
      routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
        (routeColumnProbeE C f conj s laws C₀ laws₀ A K U w eN)
        (routeColumnProbeMask C f conj s laws C₀ laws₀ A K U w eN)
        (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
          (routeColumnProbeE C f conj s laws C₀ laws₀ A K U w eN)
          (routeColumnProbeLabels C f conj s laws C₀ laws₀ A act readers hreaders K U posU w (tu z) (htu z) eN ν
            (ℓ₀ z))) ≠ 0) =
      (fun z => D z ∧
        WL.fullRowOfL (routeLifted C f conj s) readers hreaders (routeMatM C₀ f conj) A hsize ρ eN (ℓ₀ z) 1 1 (tu z) _
          (htu z) (ev z) col ≠ 0) := by
    funext z
    exact propext (and_congr_right fun hz =>
      routeColumnProbe_legs_ne_zero_iff C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K WL hsize hA hT
        hR U posU hline hcol hUρ w (tu z) (htu z) eN ν hν (ℓ₀ z) (hcons z hz) hs (ev z) (hl z hz) (hlu z hz) hL)
  rw [← key]
  exact hP

end SymPlGH.Record.Direct
