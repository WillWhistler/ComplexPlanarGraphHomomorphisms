module

public import SymPlGH.Evaluation.Odd.Record.LiftedBlocksP

/-!
# The handles of the blocks of the walk at the lifts, with the identity read off the input

Sections 12 and 14, at the lifts of the letters. As `blockHL`, with the
column of the identity at the label and the twist read off the input selection itself rather than off its selected
word (`blockHLS`): an input that is a term over a program (a typed term over the typed decorated program) reads the
column of the identity along the term, memoised at its references. The handle represents the row of the block where
the identity column represents the row of the identity of the selected word of the input (`blockHLS_rep`, by
`wordHL_rep`), and the column program of the leaf functions computes it where the identity program computes that
column (`blkColProgram_run_blockHLS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section Blocks

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (Tb : EvenTables M hsize Λ val) (inProgram : CExpr S → H) {d : ℕ}
  (occH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → Tb.Entry)
  (idColS : H → R.Perms → H → AL.Sel → Fin M.blocks → Tb.Entry)
  (H11 : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Fin M.blocks → Tb.Entry)

/-- **The handle of a block at the lifts, the identity read off the input** (Sections 12 and 14): an occurrence by
its handle at the label and the twist; any other block by the composite step of the column of the identity of its
input at the label and the twist with its handle at the label and the twist `1` on the input moved by the label at its
left lift. -/
def blockHLS (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
    (col : Fin M.blocks) : Tb.Entry :=
  match c with
  | .occ _ => occH c y off ρ h s σ col
  | _ => Tb.compE (idColS ρ h s σ col) fun c' => H11 c y off ρ (AL.move h (permLift (inProgram c) ρ) σ) c'

/-- Off the occurrences the handle of a block is the composite step of the identity column and the handle at the label
and the twist `1`. -/
theorem blockHLS_of_ne_occ {c : CExpr S} (hc : ∀ k, c ≠ .occ k) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms)
    (s : H) (σ : AL.Sel) (col : Fin M.blocks) :
    blockHLS AL Tb inProgram occH idColS H11 c y off ρ h s σ col =
      Tb.compE (idColS ρ h s σ col) fun c' => H11 c y off ρ (AL.move h (permLift (inProgram c) ρ) σ) c' := by
  cases c <;> first | exact absurd rfl (hc _) | rfl

end Blocks

section Rep

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} (W : WordLines M)
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K) (A : H → Matrix R.Reg R.Reg L.K)
  {act : H → R.Perms → R.Perms} {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (AL : LiftSelAlg n readers R.Perms H (T.moveSel readers hreaders)) (inProgram : CExpr S → H) {d : ℕ}
  (occH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → Tb.Entry)
  (idColS : H → R.Perms → H → AL.Sel → Fin M.blocks → Tb.Entry)
  (H11 : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Fin M.blocks → Tb.Entry)

/-- **The handle of a block other than an occurrence represents its row at the lifts** (Section 14 at the lifts, the
label and the twist split off by `fullRowOfL_split`): where the identity column of the input represents the row of the
identity of its selected word at the label and the twist, the handle at the label and the twist `1` on the moved input
represents the row of the node there, and the row is in the lines, for a node keeping its selected parts at a
consistent labelling, its moved input and its output of line letters (`wordHL_rep`). -/
theorem blockHLS_rep (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    {c : CExpr S} (hc : ∀ k, c ≠ .occ k) {u v : List (Fin n)} (e : Expr S u v) (ρ : H)
    (ℓ : Expr.Labels R.Perms readers e)
    (hcon : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (y : List (Fin d)) (off : ℕ) (h : R.Perms)
    (s : H) (σ : AL.Sel) (tu : TSel readers) (eu : tu.letters = u)
    (em : (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (hlm : ∀ x ∈ T.selWord readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) (leftLift T.σ u ρ),
      M.isLine x.1)
    (hlv : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1) (col : Fin M.blocks)
    (hid : Tb.Represents (idColS ρ h s σ col) (W.idRowL T readers hreaders S mat A hsize ρ h s tu col))
    (h11 : ∀ c', Tb.Represents (H11 c y off ρ (AL.move h (permLift (inProgram c) ρ) σ) c')
      (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1
        (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) _ em ev c'))
    (hin : InLines Tb.rep (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev col)) :
    Tb.Represents (blockHLS AL Tb inProgram occH idColS H11 c y off ρ h s σ col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev col) := by
  rw [blockHLS_of_ne_occ AL Tb inProgram occH idColS H11 hc]
  exact W.wordHL_rep T readers hreaders mat A Tb hA hT hR ρ e ℓ hcon hs h s tu eu em ev hlm hlv col hid h11 hin

end Rep

namespace EvenProg

section Run

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] {readers : Fin n → ℕ} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv}
  {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ}
  {St : Type} {eSt : BitEncoding St}
  {enc : AL.Sel → St} {E : Type} {eE : BitEncoding E} {tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB}
  {occBP idBP h11BP : Program (E × WFrame (LiftSt H R.Perms) St) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (colBits T LB)}
  (env : E) (y : List (Fin d))

/-- **The column program at a block is the handle of the block with the identity read off the input**
(`blockHLS`): where the program of the occurrences gives the handle of an occurrence, and off the occurrences the
identity program gives the identity column of the input at the label and the twist and the program at the label and
the twist `1` gives the handle there on the moved input. -/
theorem blkColProgram_run_blockHLS {s : CExpr S} {q v : ℕ} (htag : tagP.run (env, rootAt q s) = rootTag s) (off : ℕ)
    (st : LiftSt H R.Perms) (σ : AL.Sel)
    {occH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry}
    {idColS : H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry}
    {H11 : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Fin M.blocks → T.Entry}
    (hocc : ∀ k, s = .occ k → occBP.run (env, (0, rootAt q s, v, off, st, enc σ)) =
      fun col => occH s (yseg y v s) off st.1 st.2.1 st.2.2 σ col)
    (hid : (∀ k, s ≠ .occ k) → idBP.run (env, (0, rootAt q s, v, off, st, enc σ)) = idColS st.1 st.2.1 st.2.2 σ)
    (h11 : (∀ k, s ≠ .occ k) → h11BP.run (env, (0, rootAt q s, v, off, st, enc σ)) =
      H11 s (yseg y v s) off st.1 (AL.move st.2.1 (permLift (inProgram s) st.1) σ)) :
    (blkColProgram (liftStBits R H) eSt T LB eE tagP occBP idBP h11BP).run (env, (0, rootAt q s, v, off, st, enc σ)) =
      fun col => blockHLS AL T inProgram occH idColS H11 s (yseg y v s) off st.1 st.2.1 st.2.2 σ col := by
  by_cases hs : ∃ k, s = .occ k
  · obtain ⟨k, rfl⟩ := hs
    simp only [blkColProgram, ifProgram_run, isNatProgram_run, blkTagProgram_run, htag, rootTag, decide_true, ↓reduceIte]
    exact hocc k rfl
  · have hs' : ∀ k, s ≠ .occ k := fun k h => hs ⟨k, h⟩
    have ht : rootTag s ≠ 0 := by
      cases s with
      | occ k => exact absurd rfl (hs' k)
      | select ls => cases ls <;> simp [rootTag]
      | _ => simp [rootTag]
    simp only [blkColProgram, ifProgram_run, isNatProgram_run, blkTagProgram_run, htag, ht, decide_false, Bool.false_eq_true, ↓reduceIte,
      Program.comp_run, Program.fanout_run, compColProgram_run, hid hs', h11 hs']
    funext col
    rw [blockHLS_of_ne_occ AL T inProgram occH idColS H11 hs']
    rfl

end Run

end EvenProg

end SymPlGH.Evaluation.Odd.Record
