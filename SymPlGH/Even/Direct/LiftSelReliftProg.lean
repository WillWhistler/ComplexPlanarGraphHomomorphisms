module

public import SymPlGH.Even.Direct.LiftSelReliftCuts
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHandlesP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL

/-!
# The term operations of the relifting algebra as programs

Lemma 14.37, at the typed datum (Lemma 14.34). The move of the relifting algebra on the
annotated tokens of a term is the move of the tokens at the running lifts followed by their retyping from the lift of
the move (`moveRtLP`, `moveRtLP_run`; `rtAtProgram` the retyping at a left lift). The retyping keeps the references to nodes
with the empty word, so it reads the lengths of the nodes from a context (`lensP`); on the environment of the walk at
the lifts these are the lengths of the context of its base (`tdLensProgram`, `moveRtProgram`, `moveRtProgram_run`). The cuts and the
concatenation are those of the typed terms. On these programs the term operations of the walk at the lifts are those
of the relifting algebra, with its move laws (`walkOpsL_liftSelRelift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok catTok DCtx permsBits WEnvL wenvLBits LedgerOps)
open SymPlGH.Record.Direct.CompileProg (NB lensOf)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run zipP zipP_run)

section Lens

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)

/-- **The lengths of the nodes of the context of the base of the environment of the walk at the lifts**, as a
program. -/
def tdLensProgram : Program (WEnvL Tb Gl R₀ H d) (List ℕ) (wenvLBits Tb LB Gl R₀ H d) (listBitEncoding NB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst (EvenProg.dctxBits RT) _).comp
    ((projectFirst (EvenProg.rctxBits Tb LB) _).comp ((projectFirst _ (prodBitEncoding CompileProg.wIsB
      (prodBitEncoding (EvenProg.otabBits RT) (EvenProg.otabBits RT)))).comp (EvenProg.elBaseProgram Tb LB Gl R₀ H d)))))

omit [Group H] in
/-- Running the program `tdLensProgram Tb LB Gl R₀ H d` on `e` returns `e.2.2.1.1.1.2.1`. -/
theorem tdLensProgram_run (e : WEnvL Tb Gl R₀ H d) : (tdLensProgram Tb LB Gl R₀ H d).run e = e.2.2.1.1.1.2.1 := by
  simp only [tdLensProgram, Program.comp_run, projectFirst_run, projectSecond_run, EvenProg.elBaseProgram_run]

end Lens

section Prog

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {n : ℕ} {H : Type} [Group H]
    [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  {C : Type} {eC : BitEncoding C} (lensP : Program C (List ℕ) eC (listBitEncoding NB))

/-- **The retyping of annotated tokens from a left lift**, as a program on a context, the lift and the tokens: every
token at the running lift before it, the lengths of the nodes read from the context. -/
def rtAtProgram : Program (C × (H × List (Tok RT × (H × H)))) (List (Tok RT × (H × H)))
    (prodBitEncoding eC (prodBitEncoding (liftBits H) (aToksBits RT H))) (aToksBits RT H) :=
  let I := prodBitEncoding eC (prodBitEncoding (liftBits H) (aToksBits RT H))
  let l : Program _ H I (liftBits H) := (projectFirst _ _).comp (projectSecond _ _)
  let xs : Program _ (List (Tok RT × (H × H))) I (aToksBits RT H) := (projectSecond _ _).comp (projectSecond _ _)
  let πs : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    mapWithProgram xs ((projectFirst _ _).comp ((projectSecond _ _).comp (entProgram _)))
  mapWithProgram (zipP 1 xs ((runLiftsProgram (H := H)).comp (l.fanout πs)))
    (retypeATokProgram T readers hreaders un hun act (lensP.comp (projectFirst _ _)))

/-- Running the program `rtAtProgram T readers hreaders un hun act lensP` on `(c, (l, xs))` returns `rtAt
T readers hreaders un hun act (lensP.run c) l xs`. -/
theorem rtAtProgram_run (c : C) (l : H) (xs : List (Tok RT × (H × H))) :
    (rtAtProgram T readers hreaders un hun act lensP).run (c, (l, xs)) =
      rtAt T readers hreaders un hun act (lensP.run c) l xs := by
  simp only [rtAtProgram, mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, runLiftsProgram_run, entProgram_run]
  rw [rtAt, zipWith_eq_map_zip_swap]
  exact List.map_congr_left fun p _ => retypeATokProgram_run T readers hreaders un hun act _ p.1 p.2 _

/-- **The move of the relifting algebra on annotated tokens**, as a program on a context, the label, the lift and the
tokens: the move at the running lifts, then the retyping from the lift of the move with the lengths of the nodes read
from the context. -/
def moveRtLP : Program (C × (RT.Perms × (H × List (Tok RT × (H × H))))) (List (Tok RT × (H × H)))
    (prodBitEncoding eC (prodBitEncoding (permsBits (R := RT)) (prodBitEncoding (liftBits H) (aToksBits RT H))))
    (aToksBits RT H) :=
  (rtAtProgram T readers hreaders un hun act lensP).comp ((projectFirst _ _).fanout
    (((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))).fanout
      ((moveATokSP T readers hreaders un hun act).comp (projectSecond _ _))))

/-- Running the program `moveRtLP T readers hreaders un hun act lensP` on `(c, (g, (l, xs)))`
returns the value of `rtAt` given in the statement. -/
theorem moveRtLP_run (c : C) (g : RT.Perms) (l : H) (xs : List (Tok RT × (H × H))) :
    (moveRtLP T readers hreaders un hun act lensP).run (c, (g, (l, xs))) =
      rtAt T readers hreaders un hun act (lensP.run c) l (moveAToks T readers hreaders un hun act g l xs) := by
  simp only [moveRtLP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, rtAtProgram_run,
    moveATokSP_run]

end Prog

section Walk

variable {L : ExactFieldPresentation} {RT R : RecordDatum L} [R.PrincipalReaders] [RT.PrincipalReaders] {laws : R.Laws}
    {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {d : ℕ} {n : ℕ} {H : Type} [Group H] [Fintype H]
  [DecidableEq H] (T : LiftedLetters RT n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin n)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)

/-- **The move of the relifting algebra on annotated tokens at the walk at the lifts**, as a program on the environment
of the walk, the label, the lift and the tokens: `moveRtLP` with the lengths of the nodes of the context of the base of
the environment (`tdLensProgram`). -/
def moveRtProgram : Program (WEnvL Tb Gl R₀ H d × (RT.Perms × (H × List (Tok RT × (H × H))))) (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (permsBits (R := RT))
      (prodBitEncoding (liftBits H) (aToksBits RT H)))) (aToksBits RT H) :=
  moveRtLP T readers hreaders un hun act (tdLensProgram Tb LB Gl R₀ H d)

/-- Running the program `moveRtProgram T readers hreaders un hun act` on `(e, (g, (l, xs)))` returns the
value of `rtAt` given in the statement. -/
theorem moveRtProgram_run (e : WEnvL Tb Gl R₀ H d) (g : RT.Perms) (l : H) (xs : List (Tok RT × (H × H))) :
    (moveRtProgram (LB := LB) T readers hreaders un hun act).run (e, (g, (l, xs))) =
      rtAt T readers hreaders un hun act e.2.2.1.1.1.2.1 l (moveAToks T readers hreaders un hun act g l xs) := by
  rw [moveRtProgram, moveRtLP_run, tdLensProgram_run]

end Walk

section Ops

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS

/-- **The term operations of the walk at the lifts on the annotated tokens of the relifting algebra** (`WalkOpsL`):
the pruned cuts at the context of the typed program and the concatenation are those of the typed terms, the move is
the move at the running lifts retyped from the lift of the move with the lengths of the nodes of the typed program,
and the moves satisfy the laws of the lifts (Lemma 14.34). -/
theorem walkOpsL_liftSelRelift {S : CouponSignature R₀.letters} {d : ℕ}
    (HoutL : CExpr S → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    (tab : List (H × H)) (htab : TabReads T untyped PT DT tab) (vals' : List RT.Perms)
    (hC : DCtx.Fits (PT, lensOf PT, vals') DT)
    (tk dr : List (Tok RT × (H × H)) → ℕ → List (Tok RT × (H × H)))
    (htk : ∀ xs k, tk xs k = cutATok T untyped (EvenProg.termTakeProgram RT).run (PT, lensOf PT, vals') tab xs k)
    (hdr : ∀ xs k, dr xs k = cutATok T untyped (EvenProg.termDropProgram RT).run (PT, lensOf PT, vals') tab xs k)
    (mvS : RT.Perms → H → List (Tok RT × (H × H)) → List (Tok RT × (H × H))) (lens : List ℕ)
    (hlens : ∀ a, lens.getD a 0 = (PT).len a)
    (hmv : ∀ g l xs, mvS g l xs =
      rtAt T readers hreaders untyped hun act lens l (moveAToks T readers hreaders untyped hun act g l xs))
    (ct : List (Tok RT × (H × H)) → List (Tok RT × (H × H)) → List (Tok RT × (H × H)))
    (hct : ∀ xs ys, ct xs ys = xs ++ ys ++ [(catTok, (1, 1))]) :
    EvenProg.WalkOpsL act (ART) HoutL (fun σ => encTyped T untyped tab σ.1) (fun _ => True) T.σ tk dr mvS ct where
  tk_enc σ k _ := by
    rw [htk]
    exact cutATok_take_encTyped T untyped PT DT vals' hC tab σ.1 σ.2 k
  dr_enc σ k _ := by
    rw [hdr]
    exact cutATok_drop_encTyped T untyped PT DT vals' hC tab σ.1 σ.2 k
  mv_enc g l σ _ := by
    rw [hmv, moveAToks_encTyped T readers hreaders untyped hun act PT DT htab g σ.1 l σ.2]
    exact retypeAToks_encTyped lo tl loT P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate htab hlens _ l
      (noDupRef_moveTyped T readers hreaders untyped hun act PT DT g l σ.1 σ.2)
  ct_enc a b _ _ := by
    rw [hct]
    exact (encTyped_cat T untyped tab a.1 b.1).symm
  inv_take _ _ _ := trivial
  inv_drop _ _ _ := trivial
  inv_move _ _ _ _ := trivial
  inv_cat _ _ _ _ := trivial
  inv_out _ _ _ _ _ _ := trivial
  take_move k g l σ :=
    liftSelReliftTD_take_move lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS k g l σ
  drop_move k g l σ :=
    liftSelReliftTD_drop_move lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS k g l σ
  move_move_lift a b l l' σ :=
    liftSelReliftTD_move_move_lift lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS a b l l' σ

end Ops

end SymPlGH.Record.Direct
