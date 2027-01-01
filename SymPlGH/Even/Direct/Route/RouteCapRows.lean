module

public import SymPlGH.Evaluation.Odd.Record.Row.RowWordCapReads
public import SymPlGH.Even.Direct.Route.RouteDualLines
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Even.EvenRouteCompile

/-!
# The supports of the caps of the walk of the route

For Lemma 14.36: at a node of kind O the cap pairs the two inverse lines nondegenerately, and the word tables read
a word at its positions; for Lemma 14.37: the caps of the rail words are genuine and unread; with the diagonal rule at
bends (Lemma 14.34), read at the lifts of the route (Lemma 14.24).

The expansion of the route has at a word the cap `wordCapAt`: the genuine cap of a rail word, unread, and the read cap
of every other word. At the route the permutation of a dual letter is the inverse (`routeLifted_σ_lo_dual`), the dual
of a lifted letter is the lifted dual letter at the lift after it (`routeLifted_dual`), the duals are involutive
(`EvenDatumCore.dualAt_dualAt`), and the zigzags of the letters give the rows of the cap turns of all words and the
transposed lines of the duals (`routeCapVecRows_words`, `routeDualLines`). So at a cap of the walk, its support at a
column is the union over the classes of the tuples at which its selected input word carries the reached column into the
class (`routeCap_suppAt_iff`), at a rail word by the rule of the unread caps, at every other word by the rule of the
read caps, its readers reading the slots of the input when the turns of the cap are read from an oracle value with the
slot values of the input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (C₀ : EvenDatumCore K' e names dimOf)
  {laws : (C.datum f conj).Laws} {M : MoritaLines (C.datum f conj) laws} (W : WordLines M)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount
    ((routeLifted C f conj s : LiftedLetters (C.datum f conj) (C₀.datum f conj).letters (Equiv.Perm V)).lo l a) =
      readers a)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (hsize : ∀ b, 0 < M.size b) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hr : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d) (rail : Letter → Bool)
  (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)))
  (ws : WordProgram) (wp : CExpr (C₀.datum f conj).signature → List ℕ)
  (Asel : SelAlg (C.datum f conj)) {Z : Type} (O : Z → ℕ → Asel.Sel)
  (AL : Z → LiftSelAlg (C₀.datum f conj).letters readers (C.datum f conj).Perms (Equiv.Perm V)
    ((routeLifted C f conj s : LiftedLetters (C.datum f conj) (C₀.datum f conj).letters (Equiv.Perm V)).moveSel
      readers hreaders))
  (D : Z → Prop)
  (VC : WordClasses (routeLifted C f conj s : LiftedLetters (C.datum f conj) (C₀.datum f conj).letters
    (Equiv.Perm V)) M)

set_option quotPrecheck false in
local notation "𝐓" =>
  (routeLifted C f conj s : LiftedLetters (C.datum f conj) (C₀.datum f conj).letters (Equiv.Perm V))

set_option quotPrecheck false in
local notation "𝐗" => C₀.routeExpansion f conj rail table₀

set_option quotPrecheck false in
local notation "𝐜" => letterCapOf (R := C₀.datum f conj) C₀.lo (C₀.lo_dual_datum (f := f) (conj := conj))

/-- **The permutations of a letter and its dual cancel at the route**, under the mate law. -/
theorem routeLifted_σ_dual_mul (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (x : Letter) :
    𝐓.σ (C₀.lo (dualLetter x)) * 𝐓.σ (C₀.lo x) = 1 :=
  (congrArg (· * 𝐓.σ (C₀.lo x)) (routeLifted_σ_lo_dual C f conj s C₀ mate x)).trans (inv_mul_cancel _)

/-- **The lifted dual letter at the lift after a letter is the dual of the lifted letter at the route**, under the mate
law. -/
theorem routeLifted_lo_dual (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (l : Equiv.Perm V) (x : Letter) :
    𝐓.lo (𝐓.σ (C₀.lo x) * l) (C₀.lo (dualLetter x)) = (C.datum f conj).dual (𝐓.lo l (C₀.lo x)) := by
  have h := (routeLifted_dual C (f := f) (conj := conj) s mate l (C₀.lo x)).symm
  have hd : dualAt (C₀.lo x) = C₀.lo (dualLetter x) := (C₀.lo_dual_datum (f := f) (conj := conj) x).symm
  exact hd ▸ h

/-- **The support of a cap of the walk of the route at a column is the union over the classes of the tuples at which
its selected input word carries the reached column into the class** (Lemmas 14.36 and 14.37; the diagonal rule
after Lemmas 14.24 and 14.35): at a visit of the walk at a cap whose expansion is `E`, on the domain, when it has no
variable, its input has the letters of its cap turn with line letters, it has a consistent labelling reading the turns
of the oracle, its input slots are diagonal, and every block reached from a reached column by its input word has a
class; at a word off the rails, the turn coordinates of the cap are the slots of its reader layer and the oracle value
has the slot values of the input. The laws of the twists, the naturality and the values of the caps of the letters are
those of the read caps; the rows of the cap turns and the transposed lines of the duals come from the zigzags of the
letters of the route. -/
theorem routeCap_suppAt_iff (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A 𝐓 laws)
    (hR : TwistsReaders A 𝐓 readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, (C.datum f conj).LiftNatural laws 𝐓.dim 𝐓.σ (𝐓.passage laws)
      (routeMat C₀ f conj) A ρ k) (𝐜 a))
    (hut : ∀ a, Expr.Untwisted 𝐓.σ (𝐜 a)) (hcaps : ∀ a, MapRep 𝐓.dim (routeMat C₀ f conj) (𝐜 a) (capRep 1))
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (hpos : ∀ a, 0 < (C.datum f conj).readerCount a)
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin ((C.datum f conj).readerCount x)) (c : Fin M.blocks),
      ∃ c', 0 < M.mult x j c c')
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) Z (fun z => (AL z).Sel) d) {w : ℕ × Bool}
    (hn : v.node = .cap w) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}
    (hE : CExpr.expandVars 𝐗 ws v.node = some (E, qs))
    (hy : ∀ z, D z → v.y z = [])
    (hlet : ∀ z, D z → TSel.letters ((AL z).den (v.σ z)) =
      (WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map C₀.lo)
    (hlab : ∀ z, D z → ∃ ℓ : Expr.Labels (C.datum f conj).Perms readers
        (wordCapAt C₀.lo 𝐜 rail (portWordAt ws w)),
      (C.datum f conj).LiftConsistentNode laws 𝐓.dim 𝐓.σ (𝐓.passage laws) (routeMat C₀ f conj) A act readers v.ρ
        (wordCapAt C₀.lo 𝐜 rail (portWordAt ws w)) ℓ ∧
      Agrees code hrL (wordCapAt C₀.lo 𝐜 rail (portWordAt ws w)) ℓ (wordCoords ws 𝐗 wp (.cap w))
        (oracleTurns hr Asel (O z) v.node v.off))
    (hwp : railWord rail (portWordAt ws w) = false → wp (.cap w) =
      (readsSlots ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map C₀.lo)).map (· + 1))
    (hsl : railWord rail (portWordAt ws w) = false → ∀ z, D z →
      (Asel.den (O z v.off)).map (fun x => x.2.val) = ((AL z).den (v.σ z)).map fun x => x.2.val)
    (hdiag : ∀ z, D z → TurnDiag (portWordAt ws w).length (TSel.pos ((AL z).den (v.σ z))))
    (hl : ∀ z, D z → ∀ x ∈ 𝐓.selWord readers hreaders ((AL z).den (v.σ z))
      (leftLift 𝐓.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map C₀.lo) v.ρ), M.isLine x.1)
    (hcls : ∀ z, D z → ∀ c, 𝐓.Reached M v.ρ c → ∀ b,
      M.leftOf (𝐓.selWord readers hreaders ((AL z).den (v.σ z))
        (leftLift 𝐓.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map C₀.lo) v.ρ)) c = some b →
        (VC.classOf (leftLift 𝐓.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map C₀.lo) v.ρ)
          b).isSome)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W 𝐓 readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hr hrL 𝐗 ws wp Asel O AL D col z ↔
      D z ∧ ∃ K : Fin VC.classes, 𝐓.Reached M v.ρ col ∧ D z ∧
        (M.leftOf (𝐓.selWord readers hreaders ((AL z).den (v.σ z)) (leftLift 𝐓.σ E.1 v.ρ)) col).bind
          (VC.classOf (leftLift 𝐓.σ E.1 v.ρ)) = some K := by
  rw [hn] at hE
  have hE' : ((⟨_, _, wordCapAt C₀.lo 𝐜 rail (portWordAt ws w)⟩ : Σ u v, OExpr (C₀.datum f conj).signature u v),
      ([] : List ℕ)) = (E, qs) := Option.some.inj hE
  have h1 := congrArg Prod.fst hE'
  subst h1
  have hσ := routeLifted_σ_dual_mul C f conj s C₀ mate
  have hdualL := routeLifted_lo_dual C f conj s C₀ mate
  have hCV := routeCapVecRows_words C hf hc laws W hpos hrow
  have hDL := routeDualLines C hf hc laws W hpos hrow
  have hdd : ∀ a, (C.datum f conj).dual ((C.datum f conj).dual a) = a := fun a => EvenDatumCore.dualAt_dualAt a
  cases hrw : railWord rail (portWordAt ws w)
  · have heq : wordCapAt C₀.lo 𝐜 rail (portWordAt ws w) = readCap C₀.lo 𝐜 (portWordAt ws w) :=
      wordCapAt_of_not_railWord hrw
    have hX : 𝐗.cap (portWordAt ws w) = some (readCap C₀.lo 𝐜 (portWordAt ws w)) :=
      congrArg some heq
    rw [heq] at hlab
    exact RowVisit.suppAt_cap_iff W 𝐓 readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hr hrL 𝐗 ws
      wp Asel O AL D VC v hA hT hR couponLetters 𝐜 hnat hut hcaps hσ hdualL hCV hDL hdd hn hX hy hlet hlab
      (fun z hz ℓ _ hag => RowVisit.reads_cap 𝐓 readers hreaders couponOutL code hr hrL 𝐗 ws wp Asel O AL D v 𝐜 hn
        (hwp hrw) hlet (hsl hrw) z hz ℓ hag) hdiag hl hcls col z
  · have heq : wordCapAt C₀.lo 𝐜 rail (portWordAt ws w) = wordCap C₀.lo 𝐜 (portWordAt ws w) :=
      wordCapAt_of_railWord hrw
    have hX : 𝐗.cap (portWordAt ws w) = some (wordCap C₀.lo 𝐜 (portWordAt ws w)) :=
      congrArg some heq
    rw [heq] at hlab
    exact RowVisit.suppAt_unreadCap_iff W 𝐓 readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hr hrL
      𝐗 ws wp Asel O AL D VC v hA hT hR couponLetters 𝐜 hnat hut hcaps hσ hdualL hCV hDL hdd hn hX hy hlet hlab hdiag
      hl hcls col z

set_option quotPrecheck false in
local notation "𝐮" => letterCupOf (R := C₀.datum f conj) C₀.lo (C₀.lo_dual_datum (f := f) (conj := conj))

/-- **The support of a read cup of the walk of the route at a column is the union over the classes of the tuples at
which its selected output word carries the reached column into the class** (Lemmas 14.36 and 14.37; the diagonal
rule after Lemmas 14.24 and 14.35): at a visit of the walk at a cup whose expansion is `E`, on the domain, when it has
no variable and no input, it has a consistent labelling reading the turns of the oracle, the output at the lifts of
every such labelling is the output of the visit, its output slots are diagonal with line letters, and every block
reached from a reached column by its output word has a class. The laws of the twists, the naturality and the values of
the cups of the letters are those of the read cups; the rows of the turns and the transposed lines of the duals come
from the zigzags of the letters of the route. -/
theorem routeCup_suppAt_iff (inProgram outP : CExpr (C₀.datum f conj).signature → Equiv.Perm V)
    (HoutL : (z : Z) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → (AL z).Sel →
      (AL z).Sel)
    (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A 𝐓 laws)
    (hR : TwistsReaders A 𝐓 readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, (C.datum f conj).LiftNatural laws 𝐓.dim 𝐓.σ (𝐓.passage laws)
      (routeMat C₀ f conj) A ρ k) (𝐮 a))
    (hut : ∀ a, Expr.Untwisted 𝐓.σ (𝐮 a)) (hcups : ∀ a, MapRep 𝐓.dim (routeMat C₀ f conj) (𝐮 a) (cupRep 1))
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (hpos : ∀ a, 0 < (C.datum f conj).readerCount a)
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin ((C.datum f conj).readerCount x)) (c : Fin M.blocks),
      ∃ c', 0 < M.mult x j c c')
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) Z (fun z => (AL z).Sel) d) {w : ℕ × Bool}
    (hn : v.node = .cup w) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ}
    (hE : CExpr.expandVars 𝐗 ws v.node = some (E, qs))
    (hy : ∀ z, D z → v.y z = []) (hlet : ∀ z, D z → TSel.letters ((AL z).den (v.σ z)) = [])
    (hlab : ∀ z, D z → ∃ ℓ : Expr.Labels (C.datum f conj).Perms readers (readCup C₀.lo 𝐮 (portWordAt ws w)),
      (C.datum f conj).LiftConsistentNode laws 𝐓.dim 𝐓.σ (𝐓.passage laws) (routeMat C₀ f conj) A act readers v.ρ
        (readCup C₀.lo 𝐮 (portWordAt ws w)) ℓ ∧
      Agrees code hrL (readCup C₀.lo 𝐮 (portWordAt ws w)) ℓ (wordCoords ws 𝐗 wp (.cup w))
        (oracleTurns hr Asel (O z) v.node v.off))
    (hout : ∀ z, D z → ∀ ℓ : Expr.Labels (C.datum f conj).Perms readers (readCup C₀.lo 𝐮 (portWordAt ws w)),
      (C.datum f conj).LiftConsistentNode laws 𝐓.dim 𝐓.σ (𝐓.passage laws) (routeMat C₀ f conj) A act readers v.ρ
        (readCup C₀.lo 𝐮 (portWordAt ws w)) ℓ →
      Agrees code hrL (readCup C₀.lo 𝐮 (portWordAt ws w)) ℓ (wordCoords ws 𝐗 wp (.cup w))
        (oracleTurns hr Asel (O z) v.node v.off) →
      𝐓.outSelL readers hreaders couponOutL v.ρ (readCup C₀.lo 𝐮 (portWordAt ws w)) ℓ [] =
        v.outSel readers code act inProgram outP ws AL HoutL z)
    (hdiag : ∀ z, D z → TurnDiag (portWordAt ws w).length (v.outSel readers code act inProgram outP ws AL HoutL z).pos)
    (hl : ∀ z, D z → ∀ x ∈ 𝐓.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
      (leftLift 𝐓.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map C₀.lo) v.ρ), M.isLine x.1)
    (hcls : ∀ z, D z → ∀ c, 𝐓.Reached M v.ρ c → ∀ b,
      M.leftOf (𝐓.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
        (leftLift 𝐓.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map C₀.lo) v.ρ)) c = some b →
        (VC.classOf (leftLift 𝐓.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map C₀.lo) v.ρ)
          b).isSome)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W 𝐓 readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hr hrL 𝐗 ws wp Asel O AL D col z ↔
      D z ∧ ∃ K : Fin VC.classes, 𝐓.Reached M v.ρ col ∧ D z ∧
        (M.leftOf (𝐓.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
          (leftLift 𝐓.σ E.2.1 v.ρ)) col).bind (VC.classOf (leftLift 𝐓.σ E.2.1 v.ρ)) = some K := by
  rw [hn] at hE
  have hE' : ((⟨_, _, readCup C₀.lo 𝐮 (portWordAt ws w)⟩ : Σ u v, OExpr (C₀.datum f conj).signature u v),
      ([] : List ℕ)) = (E, qs) := Option.some.inj hE
  have h1 := congrArg Prod.fst hE'
  subst h1
  exact RowVisit.suppAt_cup_iff W 𝐓 readers hreaders (routeMat C₀ f conj) A act couponOutL hsize code hr hrL 𝐗 ws wp
    Asel O AL D inProgram outP HoutL VC v hA hT hR couponLetters 𝐮 hnat hut hcups (routeLifted_σ_dual_mul C f conj s C₀ mate)
    (routeLifted_lo_dual C f conj s C₀ mate) (routeCupVecRows_words C hf hc laws W hpos hrow)
    (routeDualLines C hf hc laws W hpos hrow) (fun a => EvenDatumCore.dualAt_dualAt a) hn rfl hy hlet hlab hout hdiag
    hl hcls col z

end Route

end SymPlGH.Record.Direct
