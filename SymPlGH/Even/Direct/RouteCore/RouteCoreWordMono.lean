module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreWordTP
public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlockLeaf

/-!
# The offsets of the word nodes grow after every word token

Lemmas 14.36 and 14.37.

The number of the word nodes of a subterm is the number of its word tokens, the tokens of the tags `2` to `5`
(`EvenProg.nWord_tokens`), and the offset of the word nodes before a token counts the word tokens before it
(`EvenProg.envOffP_run`). The word test of the route holds exactly at the word tokens (`routeWordTP_iff`), so after
every token where it holds the offset grows strictly (`envOffProgram_lt_of_word`): the hypothesis `hmono` of the programs of
the blocks of the cores at the word test and the offsets of the route (`routeWordTP_hmono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

/-- **After a word token the number of the word tokens grows**: before a later position there are more word tokens
than before the word token. -/
theorem sum_wordInd_take_lt (l : List CToken) {p q : ℕ} (hpq : p < q)
    (hw : EvenProg.wordInd (EvenProg.tokAt l p) = 1) :
    ((l.take p).map EvenProg.wordInd).sum < ((l.take q).map EvenProg.wordInd).sum := by
  have hp : p < l.length := by
    by_contra h
    have hd : EvenProg.tokAt l p = (10, 0, (0, false), (0, false)) := by
      unfold EvenProg.tokAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [hd] at hw
    simp [EvenProg.wordInd] at hw
  have ht : EvenProg.tokAt l p = l[p] := by
    unfold EvenProg.tokAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    rfl
  have hq : q = (p + 1) + (q - (p + 1)) := by omega
  rw [hq, List.take_add, List.take_add_one, List.getElem?_eq_getElem hp, List.map_append, List.sum_append,
    List.map_append, List.sum_append]
  rw [ht] at hw
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw]
  omega

section Mono

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ)
  {Ctx : Type} (eC : BitEncoding Ctx)

/-- **The word test of the route holds exactly at the word tokens.** -/
theorem routeWordTP_iff (x : Ctx) (e : WEnvL Tb Gl R₀ H d) (q : ℕ) :
    (routeWordTP Tb LB Gl R₀ H d eC).run ((x, e), q) = true ↔ EvenProg.wordInd (EvenProg.tokAt e.1.1.1 q) = 1 := by
  rw [routeWordTP_run, decide_eq_true_iff]
  unfold EvenProg.wordInd
  split_ifs with h <;> simp [h]

/-- **After every word token the offset of the word nodes grows strictly.** -/
theorem envOffProgram_lt_of_word (e : WEnvL Tb Gl R₀ H d) {p q : ℕ} (hpq : p < q)
    (hw : EvenProg.wordInd (EvenProg.tokAt e.1.1.1 p) = 1) :
    (EvenProg.envOffProgram Tb LB Gl R₀ H d).run (e, p) < (EvenProg.envOffProgram Tb LB Gl R₀ H d).run (e, q) := by
  rw [EvenProg.envOffP_run, EvenProg.envOffP_run]
  exact sum_wordInd_take_lt _ hpq hw

/-- **The offsets of the route grow strictly after every token where the word test of the route holds** (the
hypothesis `hmono` of `coreBlockProgsOf_reached`, at the word test `routeWordTP` and the offsets `envOffProgram` at the pair
of a context and the environment). -/
theorem routeWordTP_hmono (x : Ctx) (e : WEnvL Tb Gl R₀ H d) :
    ∀ p q, p < q → (routeWordTP Tb LB Gl R₀ H d eC).run ((x, e), p) = true →
      (envAtProgram Tb LB Gl R₀ H d eC (EvenProg.envOffProgram Tb LB Gl R₀ H d)).run ((x, e), p) <
        (envAtProgram Tb LB Gl R₀ H d eC (EvenProg.envOffProgram Tb LB Gl R₀ H d)).run ((x, e), q) := by
  intro p q hpq hw
  simp only [envAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  exact envOffProgram_lt_of_word Tb LB Gl R₀ H d e hpq ((routeWordTP_iff Tb LB Gl R₀ H d eC x e p).mp hw)

end Mono

end SymPlGH.Record.Direct
