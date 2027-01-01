module

public import SymPlGH.Even.Direct.TD.TDWalkPrograms
public import SymPlGH.Even.Direct.TD.TDTrace

/-!
# The leaf functions of the walk at the lifts at the typed datum

Lemma 14.37, at the lifts of the letters (Section 14). The walk at the lifts at the typed datum
reads its blocks by the program of the leaf function
(`leafRPL`) built from the programs of the occurrences (`occBPL`), of the identity column of the input (`idBPL`), of the
handle at the label and the twist `1` (`tdH11Program`) and of the outputs (`tdOutBP`), the leaves of the output-only walk by
the output program `tdOutOBP`, and the island cores by `islandColTD`.

The handle at the label and the twist `1` of a block other than an island core (`tdBH`) is the word handle at the typed
datum at a word node and a handle `rdH` at the other blocks read by the programs of the readers (a reader, a layer of
readers, an occurrence read at its output: `IsReaderBlock`). The blocks the walk reads are leaves without table entries
other than the transports (`TDLeafOK`). The leaves of the output-only walk are the leaves of the island cores, whose
table entries (the closure, local, strip and leaf coupons) are read by a program `tabOP` of their outputs
(`tdLeafOPK`). Then the programs compute the leaf functions of the walk at the lifts (`tdWalkLeavesLK`): at the word
nodes by the word handle at the typed datum and its output on the moved input (`tdH11P_word`, `tdOutBP_word`,
`tdOutOBPK_word`), at the table entries of the output-only walk where `tabOP` computes their outputs, at the other
blocks and leaves where the programs of the occurrences, the readers and the island hooks compute their handles and
outputs. The identities, read cups and read caps of the output-only walk may read their inputs retyped by a program on
the frame (`tdLeafOPKR`, `tdWalkLeavesLKR`; Lemma 13.25); `tdWalkLeavesLK` is the case of the identity.
With the output program of the word nodes as `tabOP`, at a term whose leaves of the output-only walk have no table
entries other than the transports, this is `tdWalkLeavesL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits NoDupRef occKeyLBits slotLBits idColLetterBits SubAt yseg rootTag BlockL)

/-! ## A selection algebra with another move -/

section WithMove

variable {n : ℕ} {readers : Fin n → ℕ} {G H : Type}
  {mvS : G → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}

/-- **The selection algebra `A` with the move `mv`**: the terms, the denotation, the explicit words, the cuts and the
concatenation of `A`, and the move `mv`, which denotes the move of the denotations. -/
abbrev LiftSelAlg.withMove (A : LiftSelAlg n readers G H mvS) (mv : G → H → A.Sel → A.Sel)
    (hmv : ∀ g l σ, A.den (mv g l σ) = mvS g l (A.den σ)) : LiftSelAlg n readers G H mvS where
  Sel := A.Sel
  den := A.den
  lit := A.lit
  den_lit := A.den_lit
  take := A.take
  den_take := A.den_take
  drop := A.drop
  den_drop := A.den_drop
  cat := A.cat
  den_cat := A.den_cat
  move := mv
  den_move := hmv

end WithMove

/-! ## The kinds of the blocks -/

section Kinds

variable {n : ℕ} {S : CouponSignature n}

/-- **The leaves read by the programs at the lifts**: every leaf other than a table entry, and the transports among
the table entries. -/
def TDLeafOK (trLabel : ℕ) : CExpr S → Prop
  | .table l _ _ => l = trLabel
  | _ => True

/-- A word node read by the programs at the lifts is a word node of the programs at the lifts. -/
theorem isTDWordNode_of_leafOK {trLabel : ℕ} {c : CExpr S} (hw : IsWordNode c) (hk : TDLeafOK trLabel c) :
    IsTDWordNode trLabel c := by
  cases c with
  | identity _ => trivial
  | cup _ => trivial
  | cap _ => trivial
  | table l s t => exact hk
  | occ _ => exact hw.elim
  | read _ => exact hw.elim
  | select _ => exact hw.elim
  | comp _ _ => exact hw.elim
  | tensor _ _ => exact hw.elim

variable (carriesC : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)

/-- **The blocks read by the programs of the readers**: a reader, a layer of readers, and an occurrence read at its
output that is not an island core. -/
def IsReaderBlock : CExpr S → Prop
  | .read _ => True
  | .select _ => True
  | .comp f g => isIslandC (.comp f g) = false ∧ occReadNode carriesC f g = true
  | _ => False

/-- A block other than an occurrence and a word node is read by the programs of the readers. -/
theorem isReaderBlock_of_blockL {c : CExpr S} (hb : BlockL carriesC isIslandC c) (ho : ∀ k, c ≠ .occ k)
    (hw : ¬ IsWordNode c) : IsReaderBlock carriesC isIslandC c := by
  cases c with
  | occ k => exact absurd rfl (ho k)
  | read _ => trivial
  | select _ => trivial
  | comp f g => exact hb
  | tensor _ _ => exact hb.elim
  | table _ _ _ => exact absurd trivial hw
  | identity _ => exact absurd trivial hw
  | cup _ => exact absurd trivial hw
  | cap _ => exact absurd trivial hw

/-- A leaf other than an occurrence and a word node is read by the programs of the readers. -/
theorem isReaderBlock_of_isLeafC {c : CExpr S} (hl : IsLeafC c) (ho : ∀ k, c ≠ .occ k) (hw : ¬ IsWordNode c) :
    IsReaderBlock carriesC isIslandC c := by
  cases c with
  | occ k => exact absurd rfl (ho k)
  | read _ => trivial
  | select _ => trivial
  | comp f g => exact hl.elim
  | tensor _ _ => exact hl.elim
  | table _ _ _ => exact absurd trivial hw
  | identity _ => exact absurd trivial hw
  | cup _ => exact absurd trivial hw
  | cap _ => exact absurd trivial hw

/-- The tag of the root token of a block read by the programs of the readers. -/
theorem rootTag_of_isReaderBlock {c : CExpr S} (hc : IsReaderBlock carriesC isIslandC c) :
    rootTag c = 1 ∨ rootTag c = 6 ∨ rootTag c = 7 ∨ rootTag c = 8 := by
  cases c with
  | read _ => exact Or.inl rfl
  | select ls => cases ls <;> simp [rootTag]
  | comp _ _ => exact Or.inr (Or.inr (Or.inr rfl))
  | occ _ => exact hc.elim
  | table _ _ _ => exact hc.elim
  | identity _ => exact hc.elim
  | cup _ => exact hc.elim
  | cap _ => exact hc.elim
  | tensor _ _ => exact hc.elim

/-- The tag of the root token of an occurrence is `0`, and of any other block it is not. -/
theorem rootTag_ne_zero_of_ne_occ {c : CExpr S} (ho : ∀ k, c ≠ .occ k) : rootTag c ≠ 0 := by
  cases c with
  | occ k => exact absurd rfl (ho k)
  | select ls => cases ls <;> simp [rootTag]
  | _ => simp [rootTag]

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Fintype H] {E : Type} (eE : BitEncoding E)
  {Ent : Type} {eEnt : BitEncoding Ent}

local notation "FR" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FB" => prodBitEncoding eE (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **At a block read by the programs of the readers the dispatch on the tag of the root token is the program of the
readers.** -/
theorem tagDispatchProgram_of_reader (tagP : Program (E × FR) ℕ FB NB) (wordP rdP : Program (E × FR) Ent FB eEnt)
    (x : E × FR) (h : tagP.run x = 1 ∨ tagP.run x = 6 ∨ tagP.run x = 7 ∨ tagP.run x = 8) :
    (tagDispatchProgram eE tagP wordP rdP rdP rdP).run x = rdP.run x := by
  rw [tagDispatchProgram_run]
  rcases h with h | h | h | h <;> simp [h]

end Kinds

/-! ## The handle at the label and the twist `1` -/

section Handle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (Tb : EvenTables M hsize Λ val)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel RT RT.Perms)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

/-- **The handle at the label and the twist `1` of a block other than an island core at the typed datum** on its moved
input: the word handle at the typed datum at a word node, the handle `rdH` at the other blocks. -/
def tdBH (rdH : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Fin M.blocks → Tb.Entry)
    (c : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AL).Sel) (col : Fin M.blocks) : Tb.Entry :=
  match c with
  | .identity _ | .cup _ | .cap _ | .table _ _ _ =>
      memoHOS laws T I lo₀ table₀ ws lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE idE
        Or Ir c ρ off 1 τ.1 col
  | _ => rdH c y off ρ τ col

/-- At a word node the handle at the label and the twist `1` is the word handle at the typed datum. -/
theorem tdBH_word (rdH : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Fin M.blocks → Tb.Entry)
    {c : CExpr R₀.signature} (hc : IsWordNode c) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AL).Sel)
    (col : Fin M.blocks) :
    tdBH T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut carries leaf letterH
        cl tr trLabel hr Pt Rd gateE idE Or Ir rdH c y off ρ τ col =
      memoHOS laws T I lo₀ table₀ ws lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr Pt Rd gateE idE
        Or Ir c ρ off 1 τ.1 col := by
  cases c with
  | identity _ => rfl
  | cup _ => rfl
  | cap _ => rfl
  | table _ _ _ => rfl
  | occ _ => exact hc.elim
  | read _ => exact hc.elim
  | select _ => exact hc.elim
  | comp _ _ => exact hc.elim
  | tensor _ _ => exact hc.elim

/-- Off the word nodes the handle at the label and the twist `1` is the handle `rdH`. -/
theorem tdBH_of_not_word (rdH : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Fin M.blocks → Tb.Entry)
    {c : CExpr R₀.signature} (hc : ¬ IsWordNode c) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AL).Sel)
    (col : Fin M.blocks) :
    tdBH T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut carries leaf letterH
        cl tr trLabel hr Pt Rd gateE idE Or Ir rdH c y off ρ τ col = rdH c y off ρ τ col := by
  cases c with
  | identity _ => exact absurd trivial hc
  | cup _ => exact absurd trivial hc
  | cap _ => exact absurd trivial hc
  | table _ _ _ => exact absurd trivial hc
  | occ _ => rfl
  | read _ => rfl
  | select _ => rfl
  | comp _ _ => rfl
  | tensor _ _ => rfl

end Handle

/-! ## The leaf functions -/

section Leaves

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (inPP : Program (WEnvL Tb Gl R₀ H d × ℕ) H (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (liftBits H))
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (EvenProg.eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb LB))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB permsBits)) (EvenProg.plBits Pt LB))
  (idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (EvenProg.peBits Pt LB))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (WG WI : ℕ) (trLabel : ℕ)
  (letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin R₀.letters, Fin (readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits readers)) (colBits Tb LB))
  (emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB)) (LKi : ℕ)
  (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
    ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
    (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
  (rdP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (colBits Tb LB))
  (rdOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
  (islP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))
  (owP : Program ((H × List ℕ) × List (Tok RT × (H × H))) (List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding (liftBits H) (listBitEncoding NB)) (aToksBits RT H)) (aToksBits RT H))

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

/-- **An output program followed by `owP` at the right lift of the frame**: the outputs of the leaves retyped at the
right lift by `owP = rtAToksProgram` in the relifting algebra (Lemma 13.25), with the lengths of the
nodes of the context
of the base of the environment, kept by `owP = projectSecond` at the typed terms. -/
def wrapOutLP (outP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (List (Tok RT × (H × H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H)) :
    Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) (List (Tok RT × (H × H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H) :=
  owP.comp (((((projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))))))).fanout
    ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst (EvenProg.dctxBits RT) _).comp
      ((projectFirst (EvenProg.rctxBits Tb LB) _).comp ((projectFirst _ (prodBitEncoding CompileProg.wIsB
        (prodBitEncoding (EvenProg.otabBits RT) (EvenProg.otabBits RT)))).comp
          ((EvenProg.elBaseProgram Tb LB Gl R₀ H d).comp (projectFirst _ _)))))))).fanout outP)

omit [Group H] in
/-- Running the program `wrapOutLP Tb LB Gl R₀ d owP outP` on `(e, (t, p, yv, off, st, xs))` returns
`owP.run ((st.1, e.2.2.1.1.1.2.1), outP.run (e, (t, p, yv, off, st, xs)))`. -/
theorem wrapOutLP_run (outP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (List (Tok RT × (H × H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
    (e : WEnvL Tb Gl R₀ H d) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (wrapOutLP Tb LB Gl R₀ d owP outP).run (e, (t, p, yv, off, st, xs)) =
      owP.run ((st.1, e.2.2.1.1.1.2.1), outP.run (e, (t, p, yv, off, st, xs))) := by
  simp only [wrapOutLP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, EvenProg.elBaseProgram_run]

/-- **The program of the leaf function of the walk at the lifts at the typed datum**: the column of an occurrence by
the program of the occurrences, of any other block by the identity column of its input with the handle at the label
and the twist `1`, its output by the output program. -/
abbrev tdLeafRP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (EvenProg.WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (EvenProg.wgRsBits (aToksBits RT H) Tb LB) :=
  EvenProg.leafRPL (liftStBits RT H) (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) (wTagP Tb LB Gl R₀ d)
    (occBPL Tb LB Gl R₀ d readers un hun occTP mI) (idBPL Tb LB T readers un hun act letProgram emptyP LKi Gl R₀ d)
    (tdH11Program Tb LB Gl R₀ d T readers hreaders un hun act inPP mvProgram leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀
      WG WI
      trLabel rdP rdP rdP)
    (wrapOutLP Tb LB Gl R₀ d owP
      (tdOutBP Tb LB Gl R₀ d T readers hreaders un hun act inPP mvProgram clP s₀ trLabel occTP mI rdOP rdOP rdOP))

/-- **The program of the leaf function of the output-only walk at the lifts at the typed datum.** -/
abbrev tdLeafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (EvenProg.WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (EvenProg.wgRsBits (aToksBits RT H) Tb LB) :=
  EvenProg.leafOPL (liftStBits RT H) (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) (wTagP Tb LB Gl R₀ d)
    (wrapOutLP Tb LB Gl R₀ d owP
      (tdOutOBP Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel occTP mI rdOP rdOP rdOP))

/-- **The program of the leaf function of the output-only walk at the lifts at the typed datum with the table entries
read by `tabOP` and the inputs of the other word nodes retyped by `rtP`.** -/
abbrev tdLeafOPKR (rtP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))))
    (tabOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (List (Tok RT × (H × H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H)) :
    Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (EvenProg.WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
      (EvenProg.wgRsBits (aToksBits RT H) Tb LB) :=
  EvenProg.leafOPL (liftStBits RT H) (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) (wTagP Tb LB Gl R₀ d)
    (wrapOutLP Tb LB Gl R₀ d owP
      (tdOutOBPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel rtP tabOP occTP mI rdOP rdOP rdOP))

variable {couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT}
  {carries : Fin RT.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry}
  {letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry}
  {cl : ℕ → Fin RT.letters} {tr : Letter → ℕ → ℕ} {gateE : Letter → ℕ → RT.Perms → Pt.LEntry}
  {idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry}
  {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} {leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry}
  {letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry}
  {emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry}

/-- **The handle of a block at the label and the twist `1` in a selection algebra `A`** (`tdH11` at `A`): an island
core by the hook of its island at its input and its output, any other block by the handle `BH`. -/
def tdH11A (A : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders)) (code : RT.Perms ↪ Fin d)
    (inProgram outP : CExpr R₀.signature → H) (ws : WordProgram) (isIslandC : CExpr R₀.signature → Bool)
    (IH : CExpr R₀.signature → List (Fin d) → ℕ → H → A.Sel → A.Sel → Fin M.blocks → Tb.Entry)
    (BH : CExpr R₀.signature → List (Fin d) → ℕ → H → A.Sel → Fin M.blocks → Tb.Entry)
    (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H → A.Sel → A.Sel)
    (c : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : A.Sel) (col : Fin M.blocks) : Tb.Entry :=
  if isIslandC c then IH c y off ρ τ (outOL code act inProgram outP ws A HoutL c y off ρ τ) col
  else BH c y off ρ τ col

set_option hygiene false in
/-- The typed terms with the move `mv`. -/
local notation "AM" => LiftSelAlg.withMove (AL) mv hmvd

/-- **The programs of the walk at the lifts compute its leaf functions at any move of the typed terms** (`WalkLeavesL`;
Lemmas 14.24, 14.34 and 14.37): `tdWalkLeavesLKR` for the typed terms with the
move `mv` computed on the annotated tokens by the move program `mvProgram` of the frames (`hmvE`), the outputs of the
leaves followed by `owP` at the right lift of the frame. The typed terms are the move `moveTyped` with
`moveATokSP` and `owP` the identity; the relifting algebra is the move followed by `retypeRef` with `moveRtProgram` and
`owP = rtAToksProgram` (Lemma 13.25). -/
theorem tdWalkLeavesLKRA
    {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
    (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
    (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (hr : ∀ a, RT.readerCount a ≤ d)
    {lo : ℕ → Letter → Fin RT.letters} {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]} {K : ℕ}
    (Or Ir : ℕ → DecoSel RT RT.Perms) (code : RT.Perms ↪ Fin d)
    (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
    (inProgram outP : CExpr R₀.signature → H) (carriesC : Fin R₀.signature.coupons → Bool)
    (isIslandC : CExpr R₀.signature → Bool) (c : CExpr R₀.signature) (y : List (Fin d))
    (occH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AL).Sel → Fin M.blocks → Tb.Entry)
    (IH : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → (AL).Sel → Fin M.blocks → Tb.Entry)
    (rdH : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Fin M.blocks → Tb.Entry)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AL).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Prop) (e : WEnvL Tb Gl R₀ H d)
    (tabOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (List (Tok RT × (H × H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
    (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → (AL).Sel)
    (rtP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))))
    (rt : CExpr R₀.signature → H → (AL).Sel → (AL).Sel) (mv : RT.Perms → H → (AL).Sel → (AL).Sel)
    (hmvd : ∀ g l σ, (AL).den (mv g l σ) = T.moveSel readers hreaders g l ((AL).den σ))
    (hmvE : ∀ g l (σ : (AL).Sel), mvProgram.run (e, (g, (l, encTyped T un e.2.1.2 σ.1))) = encTyped T un e.2.1.2 (mv g l σ).1)
    (htag : ∀ s q v, SubAt c 0 0 s q v → (wTagP Tb LB Gl R₀ d).run (e, EvenProg.rootAt q s) = rootTag s)
    (hinPP : ∀ s q v, SubAt c 0 0 s q v → inPP.run (e, EvenProg.rootAt q s) = inProgram s)
    (htab : TabReads T un P D e.2.1.2)
    (hT : EvenProg.BaseTabsS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout P D (letterCupOf lo' hd')
      (letterCapOf lo' hd') hF' Tb couponOut carries leaf letterH lo cl tr tp tin tout Or Ir Gl K e.2.2)
    (hctx : e.2.2.1.1.1 = (P, lens, vals)) (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hvals : ∀ k, D.decoVal k = vals.getD k 1)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hOr : ∀ off, NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, EvenProg.Late P j → cupFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL lo' (letterCupOf lo' hd') (decoAlg P D) Tb couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (hfbA : ∀ j b g h col, EvenProg.Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback lo' (letterCapOf lo' hd') hF' (decoAlg P D) Tb couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N) (hcl0 : clP.run 0 = cl 0) (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI)
    (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s)
    (hletW : ∀ l h s x, EvenProg.cw Tb LB (letE l h s x) ≤ LKi)
    (hempW : ∀ ρ h s, EvenProg.cw Tb LB (emptyE ρ h s) ≤ LKi) (hact : ∀ g, act 1 g = g)
    (hislLeaf : ∀ s : CExpr R₀.signature, IsLeafC s → isIslandC s = false)
    (hCk : ∀ s q v, SubAt c 0 0 s q v → BlockL carriesC isIslandC s → ∀ off (st : LiftSt H RT.Perms) (σ : (AL).Sel),
      C s (yseg y v s) off st.1 st.2.1 st.2.2 σ → TDLeafOK trLabel s)
    (hHoutB : ∀ s q v, SubAt c 0 0 s q v → BlockL carriesC isIslandC s → IsWordNode s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (AL).Sel), C s (yseg y v s) off st.1 st.2.1 st.2.2 σ →
        owP.run ((st.1, e.2.2.1.1.1.2.1), encTyped T un e.2.1.2 (tdHoutL (laws := laws) T readers hreaders un hun act P
          D hunlo hS hcons I
          lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code Or Ir s (yseg y v s) off st.1
            (mv st.2.1 (permLift (inProgram s) st.1) σ)).1) =
          encTyped T un e.2.1.2 (HoutL s (yseg y v s) off st.1 (mv st.2.1 (permLift (inProgram s) st.1) σ)).1)
    (hHoutW : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) →
      ∀ off (ρ : H) (τ : (AL).Sel), C' s (yseg y v s) off ρ τ →
        owP.run ((ρ, e.2.2.1.1.1.2.1), encTyped T un e.2.1.2 (tdHoutL (laws := laws) T readers hreaders un hun act P D
          hunlo hS hcons I lo₀
          table₀ ws couponOut cl tr trLabel hr couponOutL code Or Ir s (yseg y v s) off ρ (rt s ρ τ)).1) =
          encTyped T un e.2.1.2 (HoutL s (yseg y v s) off ρ τ).1)
    (hrtP : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) →
      ∀ off (ρ t : H) (τ : (AL).Sel), C' s (yseg y v s) off ρ τ →
        rtP.run (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1)) =
          (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 (rt s ρ τ).1)))
    (htabO : ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (AL).Sel),
      C' (.table l a b) (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ →
        owP.run ((ρ, e.2.2.1.1.1.2.1), tabOP.run (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v,
          off, (ρ, 1, t),
            encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 (outOL code act inProgram outP ws (AM) HoutL (.table l a b)
            (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ).1)
    (hoccC : ∀ k q v, SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (AL).Sel),
      C (.occ k) (yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ →
        (occBPL Tb LB Gl R₀ d readers un hun occTP mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
          fun col => occH (.occ k) (yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ col)
    (hoccO : ∀ k q v, SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (AL).Sel),
      C (.occ k) (yseg y v (.occ k)) off st.1 st.2.1 st.2.2 σ →
        owP.run ((st.1, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers hreaders un hun occTP mI).run
            (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1))) =
          encTyped T un e.2.1.2 (HoutL (.occ k) (yseg y v (.occ k)) off st.1
            (mv st.2.1 (permLift (inProgram (.occ k)) st.1) σ)).1)
    (hoccO' : ∀ k q v, SubAt c 0 0 (.occ k) q v → ∀ off (ρ : H) (t : H) (τ : (AL).Sel),
      C' (.occ k) (yseg y v (.occ k)) off ρ τ →
        owP.run ((ρ, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers hreaders un hun occTP mI).run
            (e, (5, EvenProg.rootAt q (.occ k), v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1))) =
          encTyped T un e.2.1.2 (HoutL (.occ k) (yseg y v (.occ k)) off ρ τ).1)
    (hrdC : ∀ s q v, SubAt c 0 0 s q v → IsReaderBlock carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (AL).Sel), C s (yseg y v s) off st.1 st.2.1 st.2.2 σ →
        rdP.run (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 (mv st.2.1 (permLift (inProgram s) st.1) σ).1)) =
          fun col => rdH s (yseg y v s) off st.1 (mv st.2.1 (permLift (inProgram s) st.1) σ) col)
    (hrdO : ∀ s q v, SubAt c 0 0 s q v → IsReaderBlock carriesC isIslandC s →
      ∀ off (st : LiftSt H RT.Perms) (σ : (AL).Sel), C s (yseg y v s) off st.1 st.2.1 st.2.2 σ →
        owP.run ((st.1, e.2.2.1.1.1.2.1), rdOP.run (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 (mv st.2.1 (permLift (inProgram s) st.1) σ).1))) =
          encTyped T un e.2.1.2 (outOL code act inProgram outP ws (AM) HoutL s (yseg y v s) off st.1
            (mv st.2.1 (permLift (inProgram s) st.1) σ)).1)
    (hrdO' : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → IsReaderBlock carriesC isIslandC s →
      ∀ off (ρ : H) (t : H) (τ : (AL).Sel), C' s (yseg y v s) off ρ τ →
        owP.run ((ρ, e.2.2.1.1.1.2.1), rdOP.run (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2
          τ.1))) =
          encTyped T un e.2.1.2 (HoutL s (yseg y v s) off ρ τ).1)
    (hislP : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ∀ off (ρ : H) (τ : (AL).Sel),
        islP.run (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 τ.1),
            encTyped T un e.2.1.2 (outOL code act inProgram outP ws (AM) HoutL (.comp f g) (yseg y v (.comp f g)) off ρ
              τ).1)) =
          fun col => IH (.comp f g) (yseg y v (.comp f g)) off ρ τ
            (outOL code act inProgram outP ws (AM) HoutL (.comp f g) (yseg y v (.comp f g)) off ρ τ) col) :
    EvenProg.WalkLeavesL code act inProgram outP ws (AM) HoutL Tb
      (blockHLS (AM) Tb inProgram occH (tdIdCol T readers hreaders un hun act P D hunlo hS hcons Tb letE emptyE)
        (tdH11A Tb R₀ d T readers hreaders act (AM) code inProgram outP ws isIslandC IH
        (tdBH T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut carries leaf
          letterH cl tr trLabel hr Pt Rd gateE idE Or Ir rdH) HoutL))
      carriesC isIslandC (fun σ => encTyped T un e.2.1.2 σ.1) (fun _ => True) C C' y
      (fun p yv off h σ => (tdLeafRP Tb LB Gl R₀ d T readers hreaders un hun act inPP leafP LK cupFbP capFbP Pt Rd clP
        trProgram gateEP idEP s₀ WG WI trLabel letProgram emptyP LKi occTP mI rdP rdOP mvProgram owP).run (e, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => (tdLeafOPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel occTP mI rdOP owP
        rtP tabOP).run (e, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi inPP islP
        mvProgram).run
        (e, ((10, p, yv, off, h, σ), sv))) c := by
  -- the moved input of a block as annotated tokens
  have hmv : ∀ s q v, SubAt c 0 0 s q v → ∀ (st : LiftSt H RT.Perms) (σ : (AL).Sel),
      mvProgram.run (e, (st.2.1, (permLift (inPP.run (e, EvenProg.rootAt q s)) st.1, encTyped T un e.2.1.2 σ.1))) =
        encTyped T un e.2.1.2 (mv st.2.1 (permLift (inProgram s) st.1) σ).1 := by
    intro s q v hs st σ
    rw [hinPP s q v hs]
    exact hmvE _ _ σ
  -- the identity column of the input
  have hidc : ∀ (t p v off : ℕ) (st : LiftSt H RT.Perms) (σ : (AL).Sel),
      (idBPL Tb LB T readers un hun act letProgram emptyP LKi Gl R₀ d).run
          (e, (t, p, v, off, st, encTyped T un e.2.1.2 σ.1)) =
        tdIdCol T readers hreaders un hun act P D hunlo hS hcons Tb letE emptyE st.1 st.2.1 st.2.2 σ := by
    intro t p v off st σ
    exact idBPL_run Tb LB T readers un hun act letProgram emptyP LKi Gl R₀ d hletP hempP hletW hempW hact hks P D lens vals
      e hctx hvals hsl htab t p v off st σ.1 σ.2
  -- the output handle at a word node where it is the word handle at the typed datum on an input
  have hwout : ∀ {s : CExpr R₀.signature}, IsWordNode s →
      ∀ (y' : List (Fin d)) (off : ℕ) (ρ : H) (τ τ' : (AL).Sel),
      owP.run ((ρ, e.2.2.1.1.1.2.1), encTyped T un e.2.1.2 (tdHoutL (laws := laws) T readers hreaders un hun act P D
        hunlo hS hcons I lo₀
        table₀ ws couponOut cl tr trLabel hr couponOutL code Or Ir s y' off ρ τ').1) =
          encTyped T un e.2.1.2 (HoutL s y' off ρ τ).1 →
      owP.run ((ρ, e.2.2.1.1.1.2.1), encTyped T un e.2.1.2 (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws P D couponOut
        cl tr trLabel hr Or
        Ir s ρ off τ'.1)) = encTyped T un e.2.1.2 (outOL code act inProgram outP ws (AM) HoutL s y' off ρ τ).1 := by
    intro s hw y' off ρ τ τ' hh
    have h := tdHoutL_word T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
      (laws := laws) couponOutL code Or Ir hOr hw y' off ρ τ'
    rw [← h]
    cases s with
    | occ _ => exact hw.elim
    | read _ => exact hw.elim
    | select _ => exact hw.elim
    | comp _ _ => exact hw.elim
    | tensor _ _ => exact hw.elim
    | identity _ => exact hh
    | cup _ => exact hh
    | cap _ => exact hh
    | table _ _ _ => exact hh
  refine EvenProg.walkLeavesL_of_programs (tagP := wTagP Tb LB Gl R₀ d)
    (occBP := occBPL Tb LB Gl R₀ d readers un hun occTP mI)
    (idBP := idBPL Tb LB T readers un hun act letProgram emptyP LKi Gl R₀ d)
    (h11BP := tdH11Program Tb LB Gl R₀ d T readers hreaders un hun act inPP mvProgram leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP
      idEP
      s₀ WG WI trLabel rdP rdP rdP)
    (outBP := wrapOutLP Tb LB Gl R₀ d owP
      (tdOutBP Tb LB Gl R₀ d T readers hreaders un hun act inPP mvProgram clP s₀ trLabel occTP mI rdOP rdOP rdOP))
    (outOBP := wrapOutLP Tb LB Gl R₀ d owP
      (tdOutOBPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel rtP tabOP occTP mI rdOP rdOP rdOP))
    (islandColP := islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LKi inPP islP mvProgram)
    e y htag ?_ ?_ ?_ ?_
  · -- the columns of the blocks
    intro s q v hs hb off st σ _ hC
    refine EvenProg.blkColProgram_run_blockHLS (enc := fun τ : (AM).Sel => encTyped T un e.2.1.2 τ.1)
      (tagP := wTagP Tb LB Gl R₀ d) (occBP := occBPL Tb LB Gl R₀ d readers un hun occTP mI)
      (idBP := idBPL Tb LB T readers un hun act letProgram emptyP LKi Gl R₀ d)
      (h11BP := tdH11Program Tb LB Gl R₀ d T readers hreaders un hun act inPP mvProgram leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP
        idEP s₀ WG WI trLabel rdP rdP rdP) (occH := occH)
      (idColS := tdIdCol T readers hreaders un hun act P D hunlo hS hcons Tb letE emptyE)
      (H11 := tdH11A Tb R₀ d T readers hreaders act (AM) code inProgram outP ws isIslandC IH
        (tdBH T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut carries leaf
          letterH cl tr trLabel hr Pt Rd gateE idE Or Ir rdH) HoutL) e y (htag s q v hs) off st σ ?_
        (fun _ => hidc 0 _ v off st σ) ?_
    · intro k hk
      subst hk
      exact hoccC k q v hs off st σ hC
    · intro ho
      have hil : isIslandC s = false := by
        cases s with
        | comp f g => exact hb.1
        | tensor f g => exact hb.elim
        | _ => exact hislLeaf _ trivial
      funext col
      simp only [tdH11A, hil, Bool.false_eq_true, ↓reduceIte]
      by_cases hw : IsWordNode s
      · have hk := isTDWordNode_of_leafOK hw (hCk s q v hs hb off st σ hC)
        rw [tdBH_word T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut carries
          leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir rdH hw]
        have h11 := tdH11P_word Tb LB Gl R₀ d T readers hreaders un hun act inPP mvProgram leafP LK cupFbP capFbP Pt Rd clP
          trProgram
          gateEP idEP s₀ WG WI trLabel I lo₀ table₀ ws lo' hd' hF' hr Or Ir rdP rdP rdP inProgram s hk e v (htag s q v hs)
          (hinPP s q v hs) off st σ.1 (mv st.2.1 (permLift (inProgram s) st.1) σ).1 (mv st.2.1 (permLift (inProgram s) st.1) σ).2
          (hmvE _ _ σ) hT hctx hfits hsl hks (hOr off) hG hlast hfbC hfbA hleafP hleafW hleafCol hcl hcl0 htrP hgate hid
          hGw hIw
        exact congrFun h11 col
      · have hrb := isReaderBlock_of_blockL carriesC isIslandC hb ho hw
        rw [tdBH_of_not_word T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut
          carries leaf letterH cl tr trLabel hr Pt Rd gateE idE Or Ir rdH hw]
        have hx : (wTagFrProgram Tb LB Gl R₀ d).run (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 (mv st.2.1 (permLift (inProgram s) st.1) σ).1)) = rootTag s := by
          rw [wTagFrProgram_run, htag s q v hs]
        have hd := tagDispatchProgram_of_reader (wenvLBits Tb LB Gl R₀ H d) (wTagFrProgram Tb LB Gl R₀ d)
          (tdWordColProgram Tb LB Gl R₀ d leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel
            (wTagFrProgram Tb LB Gl R₀ d)) rdP
          (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 (mv st.2.1 (permLift (inProgram s) st.1) σ).1))
          (by rw [hx]; exact rootTag_of_isReaderBlock carriesC isIslandC hrb)
        simp only [tdH11Program, Program.comp_run, movedFrLP_run]
        rw [hmv s q v hs st σ, hd, hrdC s q v hs hrb off st σ hC]
  · -- the outputs of the blocks
    intro s q v hs hb off st σ _ hC
    rw [wrapOutLP_run]
    by_cases ho : ∃ k, s = .occ k
    · obtain ⟨k, rfl⟩ := ho
      have ht0 : (wTagFrProgram Tb LB Gl R₀ d).run
          (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) = 0 := by
        rw [wTagFrProgram_run, htag _ q v hs]
        rfl
      simp only [tdOutBP, ifProgram_run, EvenProg.isNatProgram_run, ht0, decide_true, ↓reduceIte]
      exact hoccO k q v hs off st σ hC
    · have ho' : ∀ k, s ≠ .occ k := fun k h => ho ⟨k, h⟩
      have ht0 : (wTagFrProgram Tb LB Gl R₀ d).run
          (e, (0, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 σ.1)) ≠ 0 := by
        rw [wTagFrProgram_run, htag s q v hs]
        exact rootTag_ne_zero_of_ne_occ ho'
      by_cases hw : IsWordNode s
      · have hk := isTDWordNode_of_leafOK hw (hCk s q v hs hb off st σ hC)
        rw [tdOutBP_word Tb LB Gl R₀ d T readers hreaders un hun act inPP mvProgram clP s₀ trLabel I lo₀ table₀ ws lo' hd'
          hF' hr
          Or Ir occTP mI rdOP rdOP rdOP inProgram s hk e v (htag s q v hs) (hinPP s q v hs) off st σ.1
          (mv st.2.1 (permLift (inProgram s) st.1) σ).1 (mv st.2.1 (permLift (inProgram s) st.1) σ).2 (hmvE _ _ σ) hT hctx hfits
          hsl hks (hOr off) hG hlast hcl hcl0]
        exact hwout hw (yseg y v s) off st.1 _ _ (hHoutB s q v hs hb hw off st σ hC)
      · have hrb := isReaderBlock_of_blockL carriesC isIslandC hb ho' hw
        have hx : (wTagFrProgram Tb LB Gl R₀ d).run (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 (mv st.2.1 (permLift (inProgram s) st.1) σ).1)) = rootTag s := by
          rw [wTagFrProgram_run, htag s q v hs]
        have hd := tagDispatchProgram_of_reader (wenvLBits Tb LB Gl R₀ H d) (wTagFrProgram Tb LB Gl R₀ d)
          (tdWordOutProgram Tb LB Gl R₀ d T un clP s₀ trLabel (wTagFrProgram Tb LB Gl R₀ d)) rdOP
          (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1),
            encTyped T un e.2.1.2 (mv st.2.1 (permLift (inProgram s) st.1) σ).1))
          (by rw [hx]; exact rootTag_of_isReaderBlock carriesC isIslandC hrb)
        simp only [tdOutBP, ifProgram_run, EvenProg.isNatProgram_run, ht0, decide_false, Bool.false_eq_true, ↓reduceIte,
          Program.comp_run, movedFrLP_run]
        rw [hmv s q v hs st σ, hd]
        exact hrdO s q v hs hrb off st σ hC
  · -- the outputs of the leaves of the output-only walk
    intro s q v hs hl off st τ _ hC
    rw [wrapOutLP_run]
    by_cases ho : ∃ k, s = .occ k
    · obtain ⟨k, rfl⟩ := ho
      have ht0 : (wTagFrProgram Tb LB Gl R₀ d).run (e, (5, EvenProg.rootAt q (.occ k), v, off, (st.1, 1, st.2.2),
          encTyped T un e.2.1.2 τ.1)) = 0 := by
        rw [wTagFrProgram_run, htag _ q v hs]
        rfl
      simp only [tdOutOBPKR, Program.comp_run, twistOneFrLP_run, ifProgram_run, EvenProg.isNatProgram_run, ht0, decide_true,
        ↓reduceIte]
      exact hoccO' k q v hs off st.1 st.2.2 τ hC
    · have ho' : ∀ k, s ≠ .occ k := fun k h => ho ⟨k, h⟩
      by_cases hw : IsWordNode s
      · by_cases ht : ∃ l a b, s = .table l a b
        · obtain ⟨l, a, b, rfl⟩ := ht
          rw [tdOutOBPKR_table Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel rtP tabOP occTP mI rdOP rdOP rdOP
            e 5 _ v off st _ (htag _ q v hs)]
          exact htabO l a b q v hs off st.1 st.2.2 τ hC
        · have hnt : ∀ l a b, s ≠ .table l a b := fun l a b h => ht ⟨l, a, b, h⟩
          have hk : IsTDWordNode trLabel s := by
            cases s with
            | table l a b => exact absurd rfl (hnt l a b)
            | identity _ => trivial
            | cup _ => trivial
            | cap _ => trivial
            | _ => exact hw.elim
          rw [tdOutOBPKR_word Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel I lo₀ table₀ ws lo' hd' hF' hr Or
            Ir rtP tabOP occTP mI rdOP rdOP rdOP s hk hnt e v (htag s q v hs) off st τ.1 (rt s st.1 τ).1
            (rt s st.1 τ).2 (hrtP s q v hs hl hw hnt off st.1 st.2.2 τ hC) hT hctx hfits hsl hks (hOr off) hG hlast hcl
            hcl0]
          exact hwout hw _ off st.1 τ (rt s st.1 τ) (hHoutW s q v hs hl hw hnt off st.1 τ hC)
      · have hrb := isReaderBlock_of_isLeafC carriesC isIslandC hl ho' hw
        have ht0 : (wTagFrProgram Tb LB Gl R₀ d).run (e, (5, EvenProg.rootAt q s, v, off, (st.1, 1, st.2.2),
            encTyped T un e.2.1.2 τ.1)) ≠ 0 := by
          rw [wTagFrProgram_run, htag s q v hs]
          exact rootTag_ne_zero_of_ne_occ ho'
        have hd := tagDispatchProgram_of_reader (wenvLBits Tb LB Gl R₀ H d) (wTagFrProgram Tb LB Gl R₀ d)
          (tabWordOutPR Tb LB Gl R₀ d T un clP s₀ trLabel rtP tabOP (wTagFrProgram Tb LB Gl R₀ d)) rdOP
          (e, (5, EvenProg.rootAt q s, v, off, (st.1, 1, st.2.2), encTyped T un e.2.1.2 τ.1))
          (by rw [wTagFrProgram_run, htag s q v hs]; exact rootTag_of_isReaderBlock carriesC isIslandC hrb)
        simp only [tdOutOBPKR, Program.comp_run, twistOneFrLP_run, ifProgram_run, EvenProg.isNatProgram_run, ht0, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [hd, hrdO' s q v hs hl hrb off st.1 st.2.2 τ hC]
        cases s with
        | comp _ _ => exact hl.elim
        | tensor _ _ => exact hl.elim
        | _ => rfl
  · -- the island cores
    intro f g q v hs hi off st σ _
    funext col
    have e1 : (AM).move st.2.1 (permLift (inProgram (.comp f g)) st.1) σ = mv st.2.1 (permLift (inProgram (.comp f g)) st.1) σ :=
      rfl
    rw [islandColTD_run, hmv _ q v hs st σ, e1, hislP f g q v hs hi off st.1 _]
    rw [hidc, blockHLS_of_ne_occ (AM) Tb inProgram occH _ _ (fun _ h => by cases h)]
    show Tb.compE _ _ = Tb.compE _ _
    congr 1
    funext c'
    simp only [tdH11A, hi, ↓reduceIte]

end Leaves

end SymPlGH.Record.Direct
