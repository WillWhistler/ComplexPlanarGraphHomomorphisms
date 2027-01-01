module

public import SymPlGH.Decision.Even.Exist.CertFrameExists
public import SymPlGH.Decision.Even.Exist.Holds
public import SymPlGH.Paper.Section42ExactNativeRealisable
public import SymPlGH.Paper.Section42ExactAssembly

@[expose] public section

attribute [local simp] Function.swap

/-!
# The even certificate at a given bound of the letters, with its exact numbers

The construction of the even certificate from the data of the table at a given bound `Lb` of the dimensions of the
letters (`Construction.exists_cert_of_data_dims`), with the numbers of the frame that the itemised bounds of
Theorem 42.2 read: one more than the number of names is at most `B` (the names and the unit `ℂ` are pairwise
inequivalent minimal parts), the currents are two per bank letter, one in each orientation, the frame has one vertex
coupon per entry of `vsel`, and its letters are the strings of the grades, the bank letters and the letters of the
decoders of the vertex coupons (`Construction.exists_cert_of_data_counts`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.NativeOwner
open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.Decision.Even.Bound SymPlGH.Decision.Spaces.Pair
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}

namespace Construction

variable {Mi : MirrorData D.residuePalette} {BD : BankDuals E}
  {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} {vsel : Bool → List (ℕ × ℕ × ℕ × ℂ)}

/-- **The even certificate constructed from the data of the table, at a given bound of the letters**: the
construction of `exists_cert_of_data`, where the letters of the frame are bounded directly. When the words of the
strings of the grades and of the field decoders, and the bank letters, have dimension at most `Lb`, there is a
well-formed frame with the grades of the entrance and the counts of the input bound at the letter bound `Lb`,
whose certificate passes the even checks with the further identities `moreQ` and has a true augmented sentence;
the sentence has a witness with lists in the native spaces of the native class of the remainders. -/
theorem exists_cert_of_data_counts (Mi : MirrorData D.residuePalette) (BD : BankDuals E)
    (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field)
    (ty : EntranceTyped (I.replayTable FD typing) ent) (hfield : I.FieldDecodersActual FD typing)
    (hEN : EvenNames E) {d : CycCode} {q₀ : ℕ} (hrep : q₀ ^ 4 = q) (hlab : d.2.2.1 = q₀)
    (hmod : d.2.1 ∣ 2 * ent.N) {z : ℂ} (hz : ZetaLaws d.1 d.2.2.1 q d.2.2.2.1 z (CertFrame.hadM E))
    (vsel : Bool → List (ℕ × ℕ × ℕ × ℂ))
    (hvsel : ∀ sh, ∀ e ∈ vsel sh, 1 ≤ e.1 ∧ e.1 ≤ ent.N ∧ e.2.1 < (shorePairs d sh).length ∧
      e.2.2.1 < ent.fieldCount sh ∧ ent.grade sh e.2.2.1 = e.1 ∧ (∃ a < q, field sh e.2.2.1 a ≠ 0) ∧
      ∀ a < q, e.2.2.2 * E.K.complexEmbedding (E.ι (ent.vconst sh e.2.2.1)) *
        E.K.complexEmbedding (E.ι (field sh e.2.2.1 a)) =
          (replicaPat d.2.2.1 ((shorePairs d sh).getD e.2.1 (0, [])).2 a).elim 0 fun e => z ^ e)
    (hcover : ∀ sh, ∀ p < (shorePairs d sh).length, patZero ((shorePairs d sh).getD p (0, [])).2 = false →
      ∀ g, 1 ≤ g → g ≤ ent.N → 2 * g % d.2.1 = ((shorePairs d sh).getD p (0, [])).1 % d.2.1 →
        ∃ e ∈ vsel sh, e.2.1 = p ∧ e.1 = g)
    (hnV : ∀ sh, (vsel sh).length ≤ (shorePairs d sh).length * ent.N)
    (hHT : ReplicaHeadTail DL q₀ hrep)
    {P B Lb : ℕ} (hP : ∀ s, Fintype.card (TableBank DL DR s) ≤ P)
    (hB : ∀ {n : ℕ} (Z : Fin n → Word) (p : ∀ i, Matrix (WordAssign E.dim (Z i)) (WordAssign E.dim (Z i)) ℂ),
      (∀ i, (OldTable.flatObj E (Z i)).IsMinimal (p i)) →
      (∀ i j, Equivalent (OldTable.flatObj E (Z i)) (OldTable.flatObj E (Z j)) (p i) (p j) → i = j) →
        n ≤ B ∧ ∀ i, isoRank (p i) ≤ B)
    (hstrD : ∀ s j, 1 ≤ j → j ≤ ent.N → (dimsOf E.dim (ent.str s j)).prod ≤ Lb)
    (hzD : ∀ s n, n < ent.fieldCount s → (dimsOf E.dim (ent.zword s n)).prod ≤ Lb)
    (hbD : ∀ s m, m < nBank DL DR s → E.dim (E.bankN s (bankLab DL DR s m)) ≤ Lb) (c : SheetCode) :
    ∃ F : CertFrame, F.FrameOK d ∧ F.N = ent.N ∧ FrameCounts F d P B Lb ∧ F.nN + 1 ≤ B ∧
      F.curs = (List.range (2 * (nBank DL DR false + nBank DL DR true))).map (fun i =>
        (decide (nBank DL DR false ≤ i / 2), (2 * ent.N + i / 2, decide (i % 2 = 1)),
          if i % 2 = 1 then i - 1 else i + 1)) ∧
      (∀ sh, F.nV sh = (vsel sh).length) ∧
      F.nL = 2 * ent.N + (nBank DL DR false + nBank DL DR true) + (vsel false).length + (vsel true).length ∧
      (∀ Lr : List ℝ,
      evenValid moreQ c (some d) (F.parts.shape moreQ c (some d)) = true ∧
      ((evenAug (F.parts.shape moreQ c (some d)) (layOf (F.parts.shape moreQ c (some d)))).compileV []).Holds
        (SymPlGH.Decision.RealTest.envOf Lr)) ∧
      ∃ Q : RemData E, F.q₀ = q₀ ∧
        (∃ hq' : F.parts.lay.q ^ 4 = q, NativePowers ((Q.family (siteKinds DL DR)).nc Mi) F.parts.lay
          (Submodule.span ℂ (Set.range (markLegTable D (replicaColour hq'))) ⊔
            Submodule.span ℂ (Set.range (twoMarksInTable D (replicaColour hq'))) ⊔
            Submodule.span ℂ (Set.range fun H => (twoMarksInTable D (replicaColour hq') H)ᵀ))) ∧
        ∀ Lr : List ℝ, layOf (F.parts.shape moreQ c (some d)) = F.parts.lay ∧
        ∃ A : ℕ → FM, EvenWitness (F.parts.shape moreQ c (some d)) F.parts.lay Lr A
          ((Q.family (siteKinds DL DR)).nc Mi) F.nN ∧
          ∀ (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ), (evenAug (F.parts.shape moreQ c (some d)) F.parts.lay).mat
            (fillA (F.parts.shape moreQ c (some d)) F.parts.lay A v a)
            (entRolesOf (F.parts.shape moreQ c (some d))).zslot 0 0 = z := by
  classical
  have hq : 0 < q := Fin.pos_iff_nonempty.mpr inferInstance
  -- the words of the letters and the names
  let wl := consWl E ent vsel
  let U₀ := consNums E BD ent vsel q₀ 0 (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => [])
  obtain ⟨NC⟩ := exists_nameChoice Mi hEN wl U₀.nL
  have hN : NC.remData.Names NC.nN := NC.remData_names
  have hL : NC.remData.Letters wl NC.nN U₀.nL := NC.remData_letters
  have hC : NC.remData.Complete wl NC.nN U₀.nL := NC.remData_complete
  -- the blocks of every pair, their block system and the paths of the names
  choose m code e hcode hmem hsum hco hbound hunit using
    fun c l => NC.remData.exists_pairBlocks (siteKinds DL DR) Mi hN hL hC c l
  let bs : BlockSys NC.remData (siteKinds DL DR) NC.nN U₀.nL :=
    NC.remData.blockSysOf m code e hcode hmem (fun c hc l hl => hsum c l hc hl)
      (fun c hc l hl k hk => hco c l hc hl k hk)
  obtain ⟨path, hpath0, hpath⟩ := bs.exists_namePaths Mi hN hL hC
  -- the numbers and the frame without terms
  let U := consNums E BD ent vsel q₀ NC.nN NC.remData.sz m code path
  have hUnL : U.nL = U₀.nL := rfl
  let blkM : ℕ → ℕ → ℕ → FM := fun c l k =>
    (NC.remData.family (siteKinds DL DR)).flat [.rem c, .rem (l + 1)] [.rem (code c l k)] (e c l k)
  -- the letters
  have hcases := fun x (hx : x < U.nL) => letter_cases (E := E) (BD := BD) (ent := ent) (vsel := vsel) (q₀ := q₀)
    (nN := NC.nN) (ndim := NC.remData.sz) (bm := m) (bcode := code) (path := path) hx
  have hvmem : ∀ sh n, n < (vsel sh).length → (vsel sh).getD n default ∈ vsel sh := fun sh n hn =>
    FrameNums.getD_mem default hn
  have hold : ∀ x, ∀ a ∈ wl x, a.1 ∈ E.oldLetters := by
    intro x a ha
    by_cases hx : x < U.nL
    · rcases hcases x hx with ⟨sh, j, h1, hj, rfl⟩ | ⟨s, mm, hm, rfl⟩ | ⟨sh, n, hn, rfl⟩
      · rw [show wl (U.xs sh j) = ent.str sh j from wl_xs h1 hj] at ha
        exact ent.strOld sh j a ha
      · rw [show wl (U.bankX s mm) = _ from wl_bank hm, List.mem_singleton] at ha
        rw [ha]
        exact bankN_old s _
      · rw [show wl (U.zX sh n) = _ from wl_z hn] at ha
        exact ent.zOld sh _ a ha
    · rw [show wl x = [] from wl_out (not_lt.1 hx)] at ha
      exact absurd ha List.not_mem_nil
  have hchain : ∀ x < U.nL, PathChain E.letterPath 1 (wl x) := by
    intro x hx
    rcases hcases x hx with ⟨sh, j, h1, hj, rfl⟩ | ⟨s, mm, hm, rfl⟩ | ⟨sh, n, hn, rfl⟩
    · rw [show wl (U.xs sh j) = ent.str sh j from wl_xs h1 hj]
      exact ent.strBased sh j h1 hj
    · rw [show wl (U.bankX s mm) = _ from wl_bank hm]
      exact chain_bankN s _
    · rw [show wl (U.zX sh n) = _ from wl_z hn]
      exact ent.zBased sh _ (hvsel sh _ (hvmem sh n hn)).2.2.2.1
  have hdimW : ∀ W : Word, (∀ a ∈ W, a.1 ∈ E.oldLetters) →
      (W.map fun a => (I.replayTable FD typing).alphabet.dim a.1) = dimsOf E.dim W := fun W hW =>
    List.map_congr_left fun a ha => replay_dim a.1 (hW a ha)
  have hpos : ∀ x < U.nL, 0 < wholeDim E.dim wl x := by
    intro x hx
    unfold wholeDim
    rcases hcases x hx with ⟨sh, j, h1, hj, rfl⟩ | ⟨s, mm, hm, rfl⟩ | ⟨sh, n, hn, rfl⟩
    · rw [show wl (U.xs sh j) = ent.str sh j from wl_xs h1 hj, ← hdimW _ (ent.strOld sh j)]
      exact ent.prod_str_pos hq sh h1 hj
    · rw [show wl (U.bankX s mm) = _ from wl_bank hm]
      simp only [dimsOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [dim_bankN E]
      cases s
      · exact Fin.pos DL.root
      · exact Fin.pos DR.root
    · rw [show wl (U.zX sh n) = _ from wl_z hn, ← hdimW _ (ent.zOld sh _)]
      obtain ⟨-, -, -, hfc, -, ⟨a, ha, hfa⟩, -⟩ := hvsel sh _ (hvmem sh n hn)
      exact ent.prod_zword_pos hq hfc ha hfa
  -- the frame without terms and the terms of the completion generators
  have hsz : ∀ r, NC.remData.sz r = U.frame.dims.getD r 0 :=
    sz_dims NC rfl hUnL (fun _ _ => rfl) (fun _ _ => rfl)
  have TF₀ : CertFrame.TableFit E wl U.frame := ⟨rfl, fun _ _ => rfl, hold, hchain⟩
  let Mb : SlotName → FM := fun n => match n with
    | .had => CertFrame.hadM E
    | .cross => CertFrame.crossM E
    | .pass x sh o => CertFrame.passM E wl x sh o
    | .blk c l k => blkM c l k
    | _ => 0
  have TMb : CertFrame.TableMats E wl Mb := ⟨rfl, rfl, fun _ _ _ => rfl⟩
  have hgen : ∀ g < U.frame.nG, (U.frame.gen g).1.1 ≤ U.frame.nN ∧ (U.frame.gen g).1.2.1.1 < U.frame.nL ∧
      (U.frame.gen g).1.2.2 < U.frame.bm (U.frame.gen g).1.1 (pieceRem U.frame.nN (U.frame.gen g).1.2.1) := by
    intro g hg
    rw [U.nG_frame] at hg
    rw [U.gen_frame_fst hg]
    exact (U.mem_genKeys).1 (FrameNums.getD_mem default hg)
  obtain ⟨Tm, gnfd, hTm, hact, hval⟩ := CertFrame.exists_genTerms (F := U.frame) bs Mi TF₀ TMb hN hL hsz
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun k hk => ⟨(hpath k hk).1, (hpath k hk).2.1⟩)
    (fun _ _ _ _ _ => rfl) hgen (vacIdx DL DR)
  -- the frame and its matrices
  let F := U.frame.withTerms Tm
  let vnv : Bool → ℕ → ℕ := fun sh n => ((vsel sh).getD n default).2.2.1
  let vμ : Bool → ℕ → ℂ := fun sh n => ((vsel sh).getD n default).2.2.2
  let M := consM E BD ent F wl vnv vμ z blkM gnfd
  have hcurF : ∀ i < 2 * U.nBT, F.cur i = (U.shoreK (i / 2), (2 * ent.N + i / 2, FrameNums.oI i),
      FrameNums.dualI i) := fun i hi => U.cur_frame hi
  have hwlB : ∀ (s : Bool) (mm : ℕ), mm < nBank DL DR s →
      wl (U.bankX s mm) = [(E.bankN s (bankLab DL DR s mm), false)] := fun s mm hm => wl_bank hm
  have hlabB : ∀ (s : Bool) (mm : ℕ), mm < nBank DL DR s → labOf wl (U.bankX s mm) = E.bankN s (bankLab DL DR s mm) :=
    fun s mm hm => by unfold labOf; rw [hwlB s mm hm]; rfl
  have hletI : ∀ i, 2 * ent.N + i / 2 = U.bankX (U.shoreK (i / 2)) (U.mK (i / 2)) := fun i =>
    cur_letter (E := E) (BD := BD) (ent := ent) (vsel := vsel) (q₀ := q₀) (nN := NC.nN) (ndim := NC.remData.sz)
      (bm := m) (bcode := code) (path := path) i
  have hlabI : ∀ i < 2 * U.nBT, labOf wl (2 * ent.N + i / 2) =
      E.bankN (U.shoreK (i / 2)) (bankLab DL DR (U.shoreK (i / 2)) (U.mK (i / 2))) := by
    intro i hi
    rw [hletI i]
    exact hlabB _ _ (U.mK_lt (Nat.div_lt_of_lt_mul hi))
  have hwlI : ∀ i < 2 * U.nBT, wl (2 * ent.N + i / 2) = [(labOf wl (2 * ent.N + i / 2), false)] := by
    intro i hi
    rw [hlabI i hi, hletI i]
    exact hwlB _ _ (U.mK_lt (Nat.div_lt_of_lt_mul hi))
  -- the fits
  have TF : CertFrame.TableFit E wl F := ⟨rfl, fun _ _ => rfl, hold, hchain⟩
  have TM : CertFrame.TableMats E wl M := ⟨rfl, rfl, fun _ _ _ => rfl⟩
  have BF : CertFrame.BankFit E BD wl F (vacIdx DL DR) := by
    refine ⟨fun i hi => ?_, fun p hp => ?_, fun p hp => ?_, fun t ht => ?_, fun s M' => ?_⟩
    · have hi' : i < 2 * U.nBT := hi.trans_eq U.nC_frame
      rw [hcurF i hi']
      refine ⟨hwlI i hi', ?_⟩
      rw [hlabI i hi']
      exact ⟨_, rfl⟩
    · obtain ⟨i, j, hi, hj, hs, he⟩ := U.prod_mem hp
      show (F.cur (U.frame.prod p).2.1).1 = (F.cur (U.frame.prod p).1).1
      rw [he, hcurF i hi, hcurF j hj]
      exact hs
    · obtain ⟨i, j, hi, hj, hs, he⟩ := U.prod_mem hp
      have hpo : U.pOut (U.shoreK (i / 2)) (U.mK (i / 2)) (FrameNums.oI i) (U.mK (j / 2)) (FrameNums.oI j) =
          bankIdx E (U.shoreK (i / 2)) (prodOutN BD (U.shoreK (i / 2))
            (E.bankN (U.shoreK (i / 2)) (bankLab DL DR (U.shoreK (i / 2)) (U.mK (i / 2)))) (FrameNums.oI i)
            (E.bankN (U.shoreK (i / 2)) (bankLab DL DR (U.shoreK (i / 2)) (U.mK (j / 2)))) (FrameNums.oI j)) := rfl
      have hm' : U.pOut (U.shoreK (i / 2)) (U.mK (i / 2)) (FrameNums.oI i) (U.mK (j / 2)) (FrameNums.oI j) <
          nBank DL DR (U.shoreK (i / 2)) := by
        rw [hpo]; exact bankIdx_lt _ _
      have hc : F.cur (U.prodO i j) = (U.shoreK (i / 2), (U.bankX (U.shoreK (i / 2)) (U.pOut (U.shoreK (i / 2))
          (U.mK (i / 2)) (FrameNums.oI i) (U.mK (j / 2)) (FrameNums.oI j)), false), _) :=
        U.cur_curIdx hm' false
      show (F.cur (U.frame.prod p).2.2).2.1.2 = false ∧ labOf wl (F.cur (U.frame.prod p).2.2).2.1.1 =
        prodOutN BD (F.cur (U.frame.prod p).1).1 (labOf wl (F.cur (U.frame.prod p).1).2.1.1)
          (F.cur (U.frame.prod p).1).2.1.2 (labOf wl (F.cur (U.frame.prod p).2.1).2.1.1)
          (F.cur (U.frame.prod p).2.1).2.1.2
      rw [he]
      dsimp only
      rw [hc, hcurF i hi, hcurF j hj]
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [hlabB _ _ hm', hpo, bankN_bankIdx (prodOutN_mem BD _ _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩), hlabI i hi, hlabI j hj,
        hs]
    · obtain ⟨x, b, i, hx, hi, he⟩ := U.tr_mem ht
      have hto : U.tOut (x, b) (U.shoreK (i / 2)) (U.mK (i / 2)) (FrameNums.oI i) =
          bankIdx E (U.shoreK (i / 2)) (transOutN BD (wholeWord wl (x, b)) (U.shoreK (i / 2))
            (E.bankN (U.shoreK (i / 2)) (bankLab DL DR (U.shoreK (i / 2)) (U.mK (i / 2)))) (FrameNums.oI i)) := rfl
      have hm' : U.tOut (x, b) (U.shoreK (i / 2)) (U.mK (i / 2)) (FrameNums.oI i) < nBank DL DR (U.shoreK (i / 2)) := by
        rw [hto]; exact bankIdx_lt _ _
      have hc : F.cur (U.transO (x, b) i) = (U.shoreK (i / 2), (U.bankX (U.shoreK (i / 2)) (U.tOut (x, b)
          (U.shoreK (i / 2)) (U.mK (i / 2)) (FrameNums.oI i)), false), _) := U.cur_curIdx hm' false
      show (F.cur (U.frame.tr t).2.2).2.1.2 = false ∧ labOf wl (F.cur (U.frame.tr t).2.2).2.1.1 =
        transOutN BD (wholeWord wl (U.frame.tr t).1) (F.cur (U.frame.tr t).2.1).1
          (labOf wl (F.cur (U.frame.tr t).2.1).2.1.1) (F.cur (U.frame.tr t).2.1).2.1.2
      rw [he]
      dsimp only
      rw [hc, hcurF i hi]
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [hlabB _ _ hm', hto, bankN_bankIdx (transOutN_mem BD _ _ _ ⟨_, rfl⟩ _), hlabI i hi]
    · have hc := U.cur_curIdx (bankNum_lt s M') true
      rw [← vacIdx_eq (E := E) (BD := BD) (ent := ent) (vsel := vsel) (q₀ := q₀) (nN := NC.nN)
        (ndim := NC.remData.sz) (bm := m) (bcode := code) (path := path)] at hc
      refine ⟨?_, ?_, ?_, ?_⟩
      · show vacIdx DL DR s M' < U.frame.nC
        rw [U.nC_frame, vacIdx_eq (E := E) (BD := BD) (ent := ent) (vsel := vsel) (q₀ := q₀) (nN := NC.nN)
          (ndim := NC.remData.sz) (bm := m) (bcode := code) (path := path)]
        exact U.curIdx_lt (bankNum_lt s M') true
      · show (U.frame.cur (vacIdx DL DR s M')).1 = s
        rw [hc]
      · show (U.frame.cur (vacIdx DL DR s M')).2.1.2 = true
        rw [hc]
      · show wl (U.frame.cur (vacIdx DL DR s M')).2.1.1 = _
        rw [hc]
        dsimp only
        rw [hwlB s _ (bankNum_lt s M'), bankLab_bankNum]
  have BM : CertFrame.BankMats E BD wl F M :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have EF : CertFrame.EntFit ent F wl := ⟨rfl, fun sh j h1 hj => wl_xs h1 hj⟩
  have EM : CertFrame.EntMats ent F M z := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  have hvnF : ∀ sh, ∀ n < F.nV sh, F.vn sh n = (((vsel sh).getD n default).1, ((vsel sh).getD n default).2.1,
      U.zX sh n, CertFrame.termIdx (E := E) St Cat (vacIdx DL DR) ent.fixedWords
        (ent.vnode sh ((vsel sh).getD n default).2.2.1)) := by
    intro sh n hn
    have hn' : n < U.nZ sh := (U.nV_frame sh).symm ▸ hn
    have hn'' : n < (vsel sh).length := lt_of_lt_of_eq hn' (List.length_map _)
    rw [show F.vn sh n = U.frame.vn sh n from rfl, U.vn_frame hn']
    have e : (U.vsel sh).getD n default = (((vsel sh).getD n default).1, ((vsel sh).getD n default).2.1,
        CertFrame.termIdx (E := E) St Cat (vacIdx DL DR) ent.fixedWords
          (ent.vnode sh ((vsel sh).getD n default).2.2.1)) := by
      show ((vsel sh).map _).getD n default = _
      rw [List.getD_eq_getElem _ _ (by simpa using hn''), List.getElem_map, List.getD_eq_getElem _ _ hn'']
    rw [e]
  have hvnlt : ∀ sh, ∀ n < F.nV sh, n < (vsel sh).length := fun sh n hn => by
    have hn' : n < U.nZ sh := (U.nV_frame sh).symm ▸ hn
    exact lt_of_lt_of_eq hn' (List.length_map _)
  have CF : CertFrame.CpnFit I FD typing ent wl F (vacIdx DL DR) vnv vμ z d := by
    refine ⟨fun _ _ _ _ => rfl, rfl, fun sh n hn => ?_, fun sh n hn => ?_, fun sh n hn => ?_, fun sh n hn a ha => ?_⟩
    · rw [hvnF sh n hn]
    · obtain ⟨-, -, -, hfc, hgr, -, -⟩ := hvsel sh _ (hvmem sh n (hvnlt sh n hn))
      rw [hvnF sh n hn]
      exact ⟨hfc, hgr⟩
    · rw [hvnF sh n hn]
      exact wl_z (hvnlt sh n hn)
    · obtain ⟨-, -, -, -, -, -, hlink⟩ := hvsel sh _ (hvmem sh n (hvnlt sh n hn))
      rw [hvnF sh n hn]
      exact hlink a ha
  have CM : CertFrame.CpnMats I FD typing ent wl F M vnv vμ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  have RM : CertFrame.RoleMats E F wl M := ⟨fun _ _ => rfl, fun i => (pieceM_consM E BD ent F wl vnv vμ z blkM gnfd i).symm⟩
  have hnGF : F.nG = U.genKeys.length := (CertFrame.nG_withTerms _ _).trans U.nG_frame
  have hgenF : ∀ g < F.nG, F.gen g = ((U.frame.gen g).1, Tm g) := fun g hg =>
    CertFrame.gen_withTerms _ _ (by rw [U.nG_frame]; rw [hnGF] at hg; exact hg)
  have CPF : CertFrame.CplFit E wl F bs (vacIdx DL DR) gnfd := by
    refine ⟨hsz, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun k hk => ⟨(hpath k hk).1, (hpath k hk).2.1⟩,
      fun g hg t ht => ?_, fun g hg t ht sh => ?_⟩
    · have hg' : g < U.frame.nG := by rw [U.nG_frame]; rw [hnGF] at hg; exact hg
      rw [hgenF g hg] at ht ⊢
      exact (hTm g hg').2.2 t ht
    · have hg' : g < U.frame.nG := by rw [U.nG_frame]; rw [hnGF] at hg; exact hg
      rw [hgenF g hg] at ht
      rw [CertFrame.genW_withTerms]
      exact (hact g hg' t ht).2 sh
  have CPM : CertFrame.CplMats E wl F bs M gnfd := ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have BK : F.BlkFit NC.remData (siteKinds DL DR) M :=
    ⟨fun c hc l hl => ⟨fun k => e c l k, fun k => hmem c l k, hsum c l hc hl, fun k => rfl⟩⟩
  have hactF : ∀ g < F.nG, ∀ t < (F.gen g).2.length, E.ActualState (expandW wl (F.genW g) ++
      [(E.bankN false (gnfd g t).1, false), (E.bankN true (gnfd g t).2.1, false)]) (gnfd g t).2.2.1 := by
    intro g hg t ht
    have hg' : g < U.frame.nG := by rw [U.nG_frame]; rw [hnGF] at hg; exact hg
    rw [hgenF g hg] at ht
    rw [CertFrame.genW_withTerms]
    exact (hact g hg' t ht).1
  have hvalF : ∀ ex', CertFrame.CplValues E wl F ex' M gnfd := fun ex' =>
    cplValues_congr (hval ex') rfl (fun _ _ _ => rfl)
  -- the frame is well formed, with the counts
  have hOK : U.NumsOK d Tm := by
    refine ⟨hq, ent.N_pos, hrep, hlab, hmod, hpos, fun _ _ _ _ _ _ _ => bankIdx_lt _ _,
      fun _ _ _ _ _ => bankIdx_lt _ _, fun _ _ _ _ => termOK_termIdx _ _, termOK_termIdx _ _,
      fun sh e' he' => ?_, fun sh p hp hz g h1 hg hres => ?_, fun c _ l _ k _ => hcode c l k,
      fun l hl k hk => hunit 0 l rfl hl k hk, hpath0, fun k hk => bs.pathOK_letters _ 0 (hpath k hk).1,
      fun g hg => ?_⟩
    · obtain ⟨e'', he'', rfl⟩ := List.mem_map.1 he'
      obtain ⟨h1, h2, h3, -⟩ := hvsel sh e'' he''
      exact ⟨h1, h2, h3, termOK_termIdx _ _⟩
    · obtain ⟨e'', he'', hp', hg'⟩ := hcover sh p hp hz g h1 hg hres
      exact ⟨_, List.mem_map.2 ⟨e'', he'', rfl⟩, hp', hg'⟩
    · obtain ⟨hne, -, hget⟩ := hTm g (by rw [U.nG_frame]; exact hg)
      refine ⟨hne, fun v hv => ?_⟩
      obtain ⟨t, ht, rfl⟩ := FrameNums.exists_getD_eq default hv
      rw [hget t ht]
      exact U.termOK_of (fun i hi => ⟨_, bankNum_lt true _, (Option.some.inj hi).symm.trans (vacIdx_eq
          (E := E) (BD := BD) (ent := ent) (vsel := vsel) (q₀ := q₀) (nN := NC.nN) (ndim := NC.remData.sz) (bm := m)
          (bcode := code) (path := path) true _)⟩)
        (fun i hi => ⟨_, bankNum_lt false _, (Option.some.inj hi).symm.trans (vacIdx_eq
          (E := E) (BD := BD) (ent := ent) (vsel := vsel) (q₀ := q₀) (nN := NC.nN) (ndim := NC.remData.sz) (bm := m)
          (bcode := code) (path := path) false _)⟩)
  have hNB := hB NC.Z NC.p NC.minimal NC.distinct
  have hCnt : U.NumsCounts d Tm P B Lb := by
    refine ⟨hNB.1, fun i hi => ?_, fun x hx => ?_, hP, fun sh => ?_, fun c hc l hl => ?_, fun k hk => (hpath k hk).2.2,
      fun k hk a ha => bs.pathOK_idx _ 0 (Nat.zero_le _) (hpath k hk).1 a ha, fun g hg => ?_⟩
    · show NC.sz i ≤ B
      rw [NC.sz_name hi]
      exact hNB.2 _
    · show wholeDim E.dim wl x ≤ Lb
      unfold wholeDim
      rcases hcases x hx with ⟨sh, j, h1, hj, rfl⟩ | ⟨s, mm, hm, rfl⟩ | ⟨sh, n, hn, rfl⟩
      · rw [show wl (U.xs sh j) = ent.str sh j from wl_xs h1 hj]
        exact hstrD sh j h1 hj
      · rw [show wl (U.bankX s mm) = _ from wl_bank hm]
        simp only [dimsOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact hbD s mm hm
      · rw [show wl (U.zX sh n) = _ from wl_z hn]
        exact hzD sh _ (hvsel sh _ (hvmem sh n hn)).2.2.2.1
    · show ((vsel sh).map _).length ≤ _
      rw [List.length_map]
      exact hnV sh
    · have hcd : ∀ c', U.frame.cdimF c' = (NC.remData.family (siteKinds DL DR)).sz (.rem c') := by
        intro c'
        rcases c' with _ | r
        · rfl
        · show (if r + 1 = 0 then 1 else U.frame.dims.getD (r + 1 - 1) 0) = NC.remData.sz r
          rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel, hsz r]
      rw [hcd, hcd]
      exact hbound c l
    · exact (hTm g (by rw [U.nG_frame]; exact hg)).2.1
  -- the names and the unit are pairwise inequivalent minimal parts
  have hNU : NC.nN + 1 ≤ B := by
    let Z' : Fin (NC.nN + 1) → Word := Fin.cons [] NC.Z
    let p' : ∀ r, Matrix (WordAssign E.dim (Z' r)) (WordAssign E.dim (Z' r)) ℂ :=
      @Fin.cases NC.nN (fun r => Matrix (WordAssign E.dim (Z' r)) (WordAssign E.dim (Z' r)) ℂ) 1 (fun r => NC.p r)
    have hmin : ∀ r, (OldTable.flatObj E (Z' r)).IsMinimal (p' r) := by
      intro r
      refine Fin.cases ?_ (fun r => ?_) r
      · exact isMinimal_one_empty
      · exact NC.minimal r
    have hdist : ∀ r r', Equivalent (OldTable.flatObj E (Z' r)) (OldTable.flatObj E (Z' r')) (p' r) (p' r') →
        r = r' := by
      intro r r'
      refine Fin.cases ?_ (fun r => ?_) r <;> refine Fin.cases ?_ (fun r' => ?_) r'
      · exact fun _ => rfl
      · exact fun h => absurd h (NC.notUnit r')
      · exact fun h => absurd (h.symm Mi) (NC.notUnit r)
      · exact fun h => congrArg Fin.succ (NC.distinct r r' h)
    simpa using (hB Z' p' hmin hdist).1
  refine ⟨F, FrameNums.frameOK_of hOK, rfl, FrameNums.frameCounts_of hCnt, hNU, rfl,
    fun sh => (U.nV_frame sh).trans (List.length_map _), nL_cons, fun Lr => ?_, NC.remData, rfl,
    ⟨hrep, fun F' hF' => Submodule.mem_sup_left (Submodule.mem_sup_left (NC.remData.markEnd_replica_mem Mi hrep hF')),
      fun G hG => ⟨Submodule.mem_sup_left (Submodule.mem_sup_right (NC.remData.markEffect_replica_mem Mi hrep hG)),
        Submodule.mem_sup_right (NC.remData.markEffect_replica_swap_mem Mi hrep hG)⟩⟩, fun Lr => ?_⟩
  · exact CertFrame.evenValid_frame Mi Lr (FrameNums.frameOK_of hOK) TF TM BF BM EF EM CF CM ty RM CPF CPM hactF
      (hvalF _) hz hfield hL hN BK hHT
  · obtain ⟨-, hlay, hW⟩ := CertFrame.evenValid_frame_witness Mi Lr (FrameNums.frameOK_of hOK) TF TM BF BM EF EM CF
      CM ty RM CPF CPM hactF (hvalF _) hz hfield hL hN BK hHT
    exact ⟨hlay, _, hW, CertFrame.zslot_frame EM⟩

end Construction

end SymPlGH.Decision.Even.Exist
