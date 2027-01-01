module

public import SymPlGH.Even.Direct.TD.TDWalkLeaves
public import SymPlGH.Even.Direct.Compile.CompileCutCaps
public import SymPlGH.Even.Direct.Compile.CompileRecipes
public import SymPlGH.Even.Direct.NodeTurnsState
public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Evaluation.Odd.Record.Row.RowFold

/-!
# The variables and the inputs of the leaves reached by the walk are bounded

See Lemma 14.36 (at a fixed local node the legs of a leaf are within a fixed number of
coordinates), Lemma 14.34, and Lemma 14.23 (the coupons of the signature are fixed).

Every selection of letters in a compiled expression of the replay reads the input or the output word of a coupon, or
the output word but its last letter (`occExpr`, `decoderExpr`); no other part of the compilation selects letters
(`selBound_compressReplayC`). So every selection in it has at most `sigWordBound S` letters, the largest length of a
word of a coupon of the signature (`SelBound`). The nodes reached by the walk from a root are subterms of it
(`selBound_rowVisitsAt`), and at an occurrence or a reader block (a read, a selection, or an occurrence read at its
output) the variables number at most `sigWordBound S + 1` (`nVars_le_of_selBound`) and so do the letters of the input
(`inLen_le_of_selBound`): the hypotheses `hBy` and `hKd` of `routeLeaves_hLF` at `By = Kd = sigWordBound S + 1`
(`routeLeaves_hBy`, `routeLeaves_hKd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Bounds

variable {n : ℕ} {S : CouponSignature n}

/-- **The selections of an expression have at most `B` letters.** -/
def SelBound (B : ℕ) : CExpr S → Prop
  | .select ls => ls.length ≤ B
  | .comp f g => SelBound B f ∧ SelBound B g
  | .tensor f g => SelBound B f ∧ SelBound B g
  | _ => True

/-- **The largest length of a word of a coupon of the signature.** -/
def sigWordBound (S : CouponSignature n) : ℕ :=
  Finset.univ.sup fun k : Fin S.coupons => (S.input k).length + (S.output k).length

/-- The inputs of a coupon are at most the signature word bound. -/
theorem input_le_sigWordBound (k : Fin S.coupons) : (S.input k).length ≤ sigWordBound S :=
  le_trans (Nat.le_add_right _ _)
    (Finset.le_sup (f := fun k : Fin S.coupons => (S.input k).length + (S.output k).length) (Finset.mem_univ k))

/-- The outputs of a coupon are at most the signature word bound. -/
theorem output_le_sigWordBound (k : Fin S.coupons) : (S.output k).length ≤ sigWordBound S :=
  le_trans (Nat.le_add_left _ _)
    (Finset.le_sup (f := fun k : Fin S.coupons => (S.input k).length + (S.output k).length) (Finset.mem_univ k))

/-- An occurrence expression has selections bounded by the signature word bound. -/
theorem selBound_occExpr (k : Fin S.coupons) : SelBound (sigWordBound S) (occExpr k : CExpr S) :=
  ⟨input_le_sigWordBound k, trivial, output_le_sigWordBound k⟩

/-- A decoder expression has selections bounded by the signature word bound. -/
theorem selBound_decoderExpr (k : Fin S.coupons) (r : ℕ) : SelBound (sigWordBound S) (decoderExpr k r : CExpr S) :=
  ⟨input_le_sigWordBound k, trivial,
    ⟨le_trans (by simp) (output_le_sigWordBound k), trivial⟩⟩

/-- Expressions side by side keep the bound. -/
theorem selBound_tensorList {B : ℕ} : ∀ {cs : List (CExpr S)} {e : CExpr S}, (∀ c ∈ cs, SelBound B c) →
    tensorList cs = some e → SelBound B e
  | [], _, _, h => by simp [tensorList] at h
  | [c], e, hc, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc c List.mem_cons_self
  | c :: c' :: cs, e, hc, h => by
      simp only [tensorList] at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hc c List.mem_cons_self,
        selBound_tensorList (fun d hd => hc d (List.mem_cons_of_mem _ hd)) he'⟩

/-- A fresh piece has bounded selections. -/
theorem selBound_freshPiece (B : ℕ) (rl : Letter → Fin n) (ws : WordProgram) (fresh : Bool) (c : ℕ) :
    SelBound B (freshPiece rl ws fresh c : CExpr S) := by
  unfold freshPiece
  split <;> trivial

/-- Fresh pieces have bounded selections. -/
theorem selBound_zipWith_freshPiece (B : ℕ) (rl : Letter → Fin n) (ws : WordProgram) (fl : List Bool)
    (cs : List ℕ) : ∀ c ∈ List.zipWith (freshPiece (S := S) rl ws) fl cs, SelBound B c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  rw [List.getElem_zipWith]
  exact selBound_freshPiece B rl ws _ _

/-- **A coupon of a recipe selects the words of a coupon only.** -/
theorem selBound_couponExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) :
    SelBound (sigWordBound S) (couponExpr NT ws l s t) := by
  have htab : SelBound (sigWordBound S) (tableExpr NT ws l s t) := by
    unfold tableExpr freshReadOf
    split
    · rename_i r hr
      split at hr
      · exact ⟨trivial, selBound_tensorList (selBound_zipWith_freshPiece _ _ _ _ _) hr⟩
      · exact absurd hr (by simp)
    · trivial
  unfold couponExpr
  split
  · split
    · rename_i ri hri
      refine ⟨?_, htab⟩
      unfold inReadOf at hri
      split at hri
      · exact absurd hri (by simp)
      · split at hri
        · exact selBound_tensorList (selBound_zipWith_freshPiece _ _ _ _ _) hri
        · exact absurd hri (by simp)
    · exact htab
  · split
    · split
      · exact selBound_decoderExpr _ _
      · exact selBound_occExpr _
    · trivial

/-- A translated recipe selects as its coupons and its caps. -/
theorem selBound_translateRecipeCut {B : ℕ} (ra : ℕ → ℕ) {couponOf : ℕ → ℕ → ℕ → CExpr S}
    {capOf : ℕ → CExpr S} (hco : ∀ l s t, SelBound B (couponOf l s t)) (hcap : ∀ w, SelBound B (capOf w)) :
    ∀ r : SymPlGH.Record.Direct.Expr, SelBound B (translateRecipeCut ra couponOf capOf r)
  | .coupon l s t => hco l (ra s) (ra t)
  | .identity _ => trivial
  | .cup _ => trivial
  | .cap w => hcap w
  | .comp f g => ⟨selBound_translateRecipeCut ra hco hcap f, selBound_translateRecipeCut ra hco hcap g⟩
  | .tensor f g => ⟨selBound_translateRecipeCut ra hco hcap f, selBound_translateRecipeCut ra hco hcap g⟩

/-- A read piece has bounded selections. -/
theorem selBound_readPiece (B : ℕ) (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    SelBound B (readPiece a u : CExpr S) :=
  ⟨trivial, ⟨trivial, trivial⟩, trivial⟩

/-- **The compiled cap of a word with the readers of its cuts selects nothing.** -/
theorem selBound_cutCap (B : ℕ) (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), SelBound B (cutCap letter A ts : CExpr S)
  | [] => trivial
  | _ :: ts => ⟨⟨trivial, selBound_readPiece B _ _⟩, selBound_cutCap B letter A ts⟩

/-- An identity row has bounded selections. -/
theorem selBound_idRow (B : ℕ) (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ row : List (ℕ × Bool), SelBound B (idRow e0 addr row : CExpr S)
  | [] => trivial
  | _ :: row => ⟨trivial, selBound_idRow B e0 addr row⟩

/-- A read layer over a piece with bounded selections has bounded selections. -/
theorem selBound_readLayer (B : ℕ) (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) {piece : CExpr S}
    (hp : SelBound B piece) : ∀ row : List (ℕ × Bool), SelBound B (readLayer e0 addr q0 piece row)
  | [] => trivial
  | q :: row => ⟨by split <;> first | exact hp | trivial, selBound_readLayer B e0 addr q0 hp row⟩

/-- **The reads of a node select nothing**: the bound of the node is kept. -/
theorem selBound_withReads {B : ℕ} (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) {c : CExpr S}, SelBound B c →
      SelBound B (withReads letter endOf e0 addr row pieces c)
  | [], _, hc => hc
  | _ :: pieces, _, hc => by
      unfold withReads
      rw [List.foldl_cons]
      refine selBound_withReads letter endOf e0 addr row pieces ?_
      split
      · exact ⟨hc, selBound_readLayer B e0 addr _ (selBound_readPiece B _ _) row⟩
      · exact hc

/-- Rotating keeps the selections bounded. -/
theorem selBound_rotNode {B : ℕ} (e0 : ℕ) (addr : ℕ → ℕ) (p : ℕ × Bool) (row : List (ℕ × Bool)) {c : CExpr S}
    (hc : SelBound B c) : SelBound B (rotNode e0 addr p row c) :=
  ⟨⟨trivial, ⟨trivial, hc⟩, trivial⟩, ⟨⟨trivial, selBound_idRow B e0 addr row⟩, trivial⟩⟩

/-- Capping keeps the selections bounded. -/
theorem selBound_capNode {B : ℕ} (e0 : ℕ) (addr : ℕ → ℕ) (p' : ℕ × Bool) (row : List (ℕ × Bool)) {c : CExpr S}
    (hc : SelBound B c) : SelBound B (capNode e0 addr p' row c) :=
  ⟨hc, trivial, selBound_idRow B e0 addr row⟩

/-- Iterated rotation keeps the selections bounded. -/
theorem selBound_rotK {B : ℕ} (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), SelBound B x.2 → SelBound B (rotK e0 addr k x).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, _), h => selBound_rotK e0 addr k _ (selBound_rotNode e0 addr p row h)

/-- **The elimination selects as its nodes.** -/
theorem selBound_eliminate {B : ℕ} (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr S)), (∀ x ∈ nodes, SelBound B x.2) →
      ∀ x ∈ eliminate e0 addr k nodes, SelBound B x.2
  | 0, _, h => h
  | k + 1, nodes, h => by
      refine selBound_eliminate e0 addr k _ ?_
      unfold elimStep
      rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
      · rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
        · exact h
        · obtain ⟨hperm, -, -⟩ := capSplit_spec hc
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact selBound_capNode e0 addr _ _
              (selBound_rotK e0 addr _ x (h x (hperm.symm.subset List.mem_cons_self)))
          · exact h z (hperm.symm.subset (List.mem_cons_of_mem _ hz))
      · obtain ⟨hperm, -, -⟩ := fuseSplit_spec hf
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · have hx := selBound_rotK e0 addr (x.1.idxOf (q.1, q.2) + 1) x (h x (hperm.symm.subset List.mem_cons_self))
          have hy := selBound_rotK e0 addr (y.1.idxOf (q.1, !q.2)) y
            (h y (hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
          exact selBound_capNode e0 addr _ _ (selBound_rotK e0 addr _ (_, CExpr.tensor _ _) ⟨hx, hy⟩)
        · exact h z (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))

/-- Closing nodes with bounded selections gives bounded selections. -/
theorem selBound_closeNodes {B : ℕ} (e0 : ℕ) :
    ∀ nodes : List (List (ℕ × Bool) × CExpr S), (∀ x ∈ nodes, SelBound B x.2) → SelBound B (closeNodes e0 nodes)
  | [], _ => trivial
  | x :: rest, h => ⟨h x List.mem_cons_self, selBound_closeNodes e0 rest fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

variable {K : Type} [Field K] [StarRing K]

/-- **The compiled expression of a state selects the words of the coupons only** (Section 12): every selection has
at most `sigWordBound S` letters, when the nodes of list `1` and the compiled caps select within that bound. -/
theorem selBound_compressReplayC (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState)
    (hL1 : ∀ ws addr l row, SelBound (sigWordBound S) (NT.listOneNode ws addr l row))
    (hcap : ∀ w, SelBound (sigWordBound S) (capOf p w)) :
    SelBound (sigWordBound S) (compressReplayC X NT T progOf addrOf raOf capOf p) := by
  unfold compressReplayC
  refine selBound_closeNodes _ _ (selBound_eliminate _ _ _ _ ?_)
  intro x hx
  simp only [drawingNodes, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  refine selBound_withReads _ _ _ _ _ _ ?_
  unfold nodeExprC
  split
  · unfold nodeExpr
    rename_i l hl
    simp only [hl]
    split
    · exact hL1 _ _ _ _
    · split
      · exact selBound_occExpr _
      · trivial
  · exact selBound_translateRecipeCut _ (selBound_couponExpr NT _) hcap _

/-- The node tables of a catalogue have no nodes of list `1` that select. -/
theorem selBound_catalogue_listOneNode {B : ℕ} (NT : NodeTables S) (h : ∀ ws addr l row,
    NT.listOneNode ws addr l row = .identity (0, false)) (ws : WordProgram) (addr : ℕ → ℕ) (l : ℕ)
    (row : List (ℕ × Bool)) : SelBound B (NT.listOneNode ws addr l row) := by
  rw [h]
  trivial

/-- **The compiled expression of a decorated replay selects the words of the coupons only**, at node tables whose
nodes of list `1` are identities (the node tables of a catalogue): its caps are compiled with the readers of their
cuts. -/
theorem selBound_decoReplayC {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
    (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco) (p : MacroState)
    (hL1 : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false)) :
    SelBound (sigWordBound R.signature)
      (compressReplayC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p) :=
  selBound_compressReplayC X NT T _ _ _ _ p (selBound_catalogue_listOneNode NT hL1)
    fun _ => selBound_cutCap _ _ _ _

end Bounds

section Walk

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **The nodes reached by the walk from a root are subterms of it**, so they keep the bound of its selections. -/
theorem selBound_rowVisitsAt {B : ℕ} {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d}
    (h₀ : SelBound B v₀.node) {v : RowVisit S H Z (fun z => (AL z).Sel) d} {t : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v t) : SelBound B v.node := by
  induction hv with
  | root => exact h₀
  | compL _ he _ ih => rw [he] at ih; exact ih.1
  | compR _ he _ ih => rw [he] at ih; exact ih.2
  | tensorL _ he ih => rw [he] at ih; exact ih.1
  | tensorR _ he ih => rw [he] at ih; exact ih.2

/-- **At an occurrence or a reader block the variables are at most one more than the bound of the selections.** -/
theorem nVars_le_of_selBound {B : ℕ} {c : CExpr S} (hc : SelBound B c)
    (hF : (∃ k, c = .occ k) ∨ IsReaderBlock carries island c) : nVars c ≤ B + 1 := by
  rcases hF with ⟨k, rfl⟩ | hF
  · simp [nVars, CExpr.varKinds]
  · cases c with
    | read _ => simp [nVars, CExpr.varKinds]
    | select ls =>
        have : ls.length ≤ B := hc
        simp [nVars, CExpr.varKinds]; omega
    | comp f g =>
        obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hF.2
        have : ls.length ≤ B := hc.2
        simp [nVars, CExpr.varKinds]; omega
    | _ => exact hF.elim

/-- **At an occurrence or a reader block the input letters are at most one more than the bound**, the bound holding
the input words of the coupons. -/
theorem inLen_le_of_selBound {B : ℕ} (hin : ∀ k, (S.input k).length ≤ B) {c : CExpr S} (hc : SelBound B c)
    (hF : (∃ k, c = .occ k) ∨ IsReaderBlock carries island c) : inLen ws c ≤ B + 1 := by
  rcases hF with ⟨k, rfl⟩ | hF
  · simp only [inLen]; have := hin k; omega
  · cases c with
    | read _ => simp [inLen]
    | select ls =>
        have : ls.length ≤ B := hc
        simp only [inLen]; omega
    | comp f g =>
        obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hF.2
        simp only [inLen]; have := hin k; omega
    | _ => exact hF.elim

/-- **The hypothesis `hBy` of `routeLeaves_hLF`** at `By = sigWordBound S + 1`: the root of the walk a compiled
expression whose selections read words of coupons. -/
theorem routeLeaves_hBy {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d} (h₀ : SelBound (sigWordBound S) v₀.node) :
    ∀ (v : RowVisit S H Z (fun z => (AL z).Sel) d) t,
      RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) → nVars v.node ≤ sigWordBound S + 1 :=
  fun _ _ hv hF => nVars_le_of_selBound (selBound_rowVisitsAt h₀ hv) hF

/-- **The hypothesis `hKd` of `routeLeaves_hLF`** at `Kd = sigWordBound S + 1`. -/
theorem routeLeaves_hKd {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d} (h₀ : SelBound (sigWordBound S) v₀.node) :
    ∀ (v : RowVisit S H Z (fun z => (AL z).Sel) d) t,
      RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) → inLen ws v.node ≤ sigWordBound S + 1 :=
  fun _ _ hv hF => inLen_le_of_selBound input_le_sigWordBound (selBound_rowVisitsAt h₀ hv) hF

end Walk

end SymPlGH.Record.Direct
