module

public import SymPlGH.Even.Direct.Lifted.LiftedElimRotState
public import SymPlGH.Even.Direct.Replay.ReplayOracleCap

/-!
# The cap keeps the invariant at the lifts

Lemmas 14.23 and 14.34, read at the lifts. The cap
of the first two ports of a state read at a right lift `ρ` reads the state at `ρ` and its read cap at the right lift of
the second port, the left lift of the identity of the rest of the row (`nodeOL_cap_wc`). The runs of the first port
start where the mirrored runs of the second end (`runLiftL_flip`, the dual step law). When the paired runs agree after
the substitution of the cap or carry a read entry (`CapReadsG`) whose four reads cancel at the lifts
(`CapCancelL`), with the carried read pairs reading one slot at their carried lifts (`CarriedPairsL`), the pair gives
the letters of the first port one slot (`readPair_slotsL`), the read cap is diagonal and reads the positions of its
input, and the cap keeps the invariant at the lifts (`stateOK_capNodeWL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## The word nodes of a cap at the lifts -/

section CapKeysL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (outP : CExpr R₀.signature → H)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (pl : H → ℕ × Bool → mr.Lift)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- The oracle of a capped node at an inner word at the lifts is that of the node. -/
theorem nodeOL_cap_lt (ρ : H) (leaf fr fr' : ℕ → mr.M) (p' : ℕ × Bool) (row : List (ℕ × Bool))
    (x : NodeWG R₀.signature R₀) (hfr : ∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr') {k : ℕ}
    (hk : k < wordCount x.1) :
    nodeOL mr outP wv ρ leaf fr (capNodeW segs e0 addr ent p' row x) k = nodeOL mr outP wv ρ leaf fr' x k := by
  simp only [nodeOL]
  rw [nodeO_cap_lt segs e0 addr ent leaf fr fr' p' row x hfr hk]
  exact congrFun (wordLiftAtL_comp_lt outP wv ρ _ _ hk) _

/-- The oracle of a capped node beyond its words is empty. -/
theorem nodeOL_cap_high (hw0 : ∀ lam J, wv lam J (.lit []) = []) (ρ : H) (leaf fr : ℕ → mr.M) (p' : ℕ × Bool)
    (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀) (hx : KeysOK x) {k : ℕ} (hk : wordCount x.1 < k) :
    nodeOL mr outP wv ρ leaf fr (capNodeW segs e0 addr ent p' row x) k = [] :=
  nodeOL_empty mr outP wv hw0 ρ leaf fr _ (nodeO_cap_high segs e0 addr ent leaf fr p' row x hx hk)

variable {mr P outP wv pl segs e0 addr}

/-- **The word read at the read cap of a cap at the lifts**: the runs of the two ends at the values of the frames
after the substitution, the first port as a port ending at the left lift of the second, the second from its lift at
the left lift of the identity of the rest of the row. -/
theorem nodeOL_cap_wc (hWL : WordLiftsL P mr outP wv pl addr) (hPL : PortLiftsL P mr outP pl segs addr) (ρ : H)
    (leaf fr fr' : ℕ → mr.M) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀)
    (hfr : ∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr') (hx : KeysOK x) {ms0 ms1 : List AccTerm}
    (h0 : x.2.1.headD [] = ms0) (h1 : (x.2.1.drop 1).headD [] = ms1) (hl0 : ms0.length = (segs p'.1).length) :
    nodeOL mr outP wv ρ leaf fr (capNodeW segs e0 addr ent p' row x) (wordCount x.1) =
      mr.den P (pl (permLift (portPermL outP addr p') (permLift (outP (idRow e0 addr row)) ρ)) (p'.1, !p'.2))
          ((runSel segs (p'.1, !p'.2) ms0).map (AccTerm.eval leaf fr')) ++
        mr.den P (pl (permLift (outP (idRow e0 addr row)) ρ) p')
          ((runSel segs p' ms1).map (AccTerm.eval leaf fr')) := by
  simp only [nodeOL]
  rw [nodeO_cap_wc segs e0 addr ent leaf fr fr' p' row x hfr hx, h0, h1]
  show wordLiftAtL outP wv ρ (.comp x.1 (.tensor (.cap (portAt addr p')) (idRow e0 addr row))) (wordCount x.1) _ = _
  rw [wordLiftAtL_comp_ge outP wv ρ _ _ le_rfl, Nat.sub_self,
    wordLiftAtL_tensor_lt outP wv ρ _ _ (by simp only [wordCount]; omega)]
  show wv _ (.cap (portAt addr p')) _ = _
  rw [(hWL _ p').2]
  exact den_cupRunsL hPL _ p' ms0 ms1 _ hl0

variable (e0 addr)

/-- **The turn tuple of a capped state at the lifts**: that of the state at the substituted values of the frames,
then the slots of its read cap. -/
theorem oracleTurns_capL (hw0 : ∀ lam J, wv lam J (.lit []) = []) (ρ : H) (leaf fr fr' : ℕ → mr.M) (p' : ℕ × Bool)
    (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀) (hfr : ∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr')
    (hx : KeysOK x) :
    oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (capNodeW segs e0 addr ent p' row x))
        (capNode e0 addr p' row x.1) 0 =
      oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr' x) x.1 0 ++
        selTurns hr (nodeOL mr outP wv ρ leaf fr (capNodeW segs e0 addr ent p' row x) (wordCount x.1)) := by
  simp only [capNode, oracleTurns, zero_add, nWord]
  have hc : oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (capNodeW segs e0 addr ent p' row x))
      x.1 0 = oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr' x) x.1 0 :=
    oracleTurns_congr x.1 0 fun k _ hk => nodeOL_cap_lt mr outP wv segs e0 addr ent ρ leaf fr fr' p' row x hfr
      (by rw [← nWord_eq_wordCount]; omega)
  have hi : oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (capNodeW segs e0 addr ent p' row x))
      (idRow (S := R₀.signature) e0 addr row) (nWord x.1 + 1) = [] :=
    oracleTurns_idRow (R₀ := R₀) hr e0 addr _ row _ fun k hk =>
      nodeOL_cap_high mr outP wv segs e0 addr ent hw0 ρ leaf fr p' row x hx
        (by rw [nWord_eq_wordCount] at hk; omega)
  rw [hc, hi, List.append_nil, nWord_eq_wordCount]
  rfl

end CapKeysL

/-! ## The runs of a ribbon at the lifts and the cancellation of the read pairs -/

section CapCancelL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {d : ℕ} (P : DecoProgram) (mr : MemberReading R₀ RT)
  (outP : CExpr R₀.signature → H) (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **The running lift of a run of a port at the lifts**: the lift of the port ending at `lam` after the letters of
the runs before it. -/
def runLiftL (lam : H) (q : ℕ × Bool) (j : ℕ) : mr.Lift :=
  mr.afterSegs P (pl lam q) ((portSegsW segs q).take j)

/-- **Two positions carried at one variable read one slot at the lifts** (as `CarriedPairsR`, at every right lift). -/
def CarriedPairsL : Prop :=
  ∀ (ρ : H) c y (tE tL : ℕ × ℕ × Bool) (i : ℕ) (gE gL : mr.M) (uE uL : DecoLetter), Cr ρ c y tE i gE →
    Cr ρ c y tL i gL →
    (decoWordAt P tE.1 tE.2.2)[tE.2.1]? = some uE → (decoWordAt P tL.1 tL.2.2)[tL.2.1]? = some uL →
      ((mr.sel (cl ρ tE gE) gE uE).2 : ℕ) = (mr.sel (cl ρ tL gL) gL uL).2

/-- **The four reads of a read entry cancel at the lifts** (as `ReadPairCancel`, the state read at `ρ`). -/
def ReadPairCancelL (ρ : H) (x : NodeWG R₀.signature R₀) (cE cL : ℕ × ℕ × Bool) (a b : AccTerm) (l : mr.Lift) :
    Prop :=
  ∀ t ∈ x.2.2.2, t.2.1 = cE → ∀ leaf fr : ℕ → mr.M, Adm ρ x.1 leaf fr → ∀ uE uL : DecoLetter,
    (decoWordAt P cE.1 cE.2.2)[cE.2.1]? = some uE → (decoWordAt P cL.1 cL.2.2)[cL.2.1]? = some uL →
    ((mr.sel (cl ρ cE (t.1.eval leaf fr)) (t.1.eval leaf fr) uE).2 : ℕ) =
      (mr.sel (cl ρ cL ((AccTerm.mul (.mul t.1 (.inv a)) b).eval leaf fr))
        ((AccTerm.mul (.mul t.1 (.inv a)) b).eval leaf fr) uL).2 →
    ((mr.sel l (a.eval leaf fr) uE).2 : ℕ) = (mr.sel (mr.step l (mr.lo uE.1)) (b.eval leaf fr) uL).2

/-- **The read pairs of a cap cancel at the lifts** (as `CapCancelR`): for a state read at its right lift `ρ`, with the
cap at its first two ports followed by the rest `row`, at every pair of runs with a read entry, the four reads cancel
with the entering run at its running lift, the second port ending at the left lift of the identity of the rest. -/
def CapCancelL (ρ : H) (row : List (ℕ × Bool)) (p' : ℕ × Bool) (x : NodeWG R₀.signature R₀) : Prop :=
    ∀ i < (x.2.1.headD []).length, (readEntry segs ent p' x i).isSome →
    if (ent (p'.1, !p'.2)).getD i false then
      ReadPairCancelL P mr Adm cl ρ x (runLetterW segs (p'.1, !p'.2) i)
        (runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i)) ((x.2.1.headD []).getD i .one)
        (((x.2.1.drop 1).headD []).reverse.getD i .one)
        (runLiftL P mr pl segs (permLift (portPermL outP addr p') (permLift (rowPermL outP addr row) ρ))
          (p'.1, !p'.2) i)
    else
      ReadPairCancelL P mr Adm cl ρ x (runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i))
        (runLetterW segs (p'.1, !p'.2) i) (((x.2.1.drop 1).headD []).reverse.getD i .one)
        ((x.2.1.headD []).getD i .one)
        (runLiftL P mr pl segs (permLift (rowPermL outP addr row) ρ) p' (((x.2.1.drop 1).headD []).length - 1 - i))

variable {P mr outP pl segs addr}

/-- Flipping twice gives the list back. -/
theorem map_flip_flip (S : List (ℕ × Bool)) :
    (S.map fun s => (s.1, !s.2)).map (fun s => (s.1, !s.2)) = S := by
  simp [Function.comp_def]

/-- **The runs of the first end of a ribbon start where the mirrored runs of the second end end** at the lifts (the
lifts of the two ends and the dual step law). -/
theorem runLiftL_flip (hS : mr.StepDual) (hPL : PortLiftsL P mr outP pl segs addr) (lam : H) (q : ℕ × Bool)
    (i : ℕ) (hi : i ≤ (segs q.1).length) :
    runLiftL P mr pl segs (permLift (portPermL outP addr q) lam) (q.1, !q.2) i =
      runLiftL P mr pl segs lam q ((segs q.1).length - i) := by
  set S := portSegsW segs q with hSdef
  set n := (segs q.1).length with hn
  have hlen : S.length = n := by
    rw [hSdef]; unfold portSegsW; split_ifs <;> simp [hn]
  set L0 := pl (permLift (portPermL outP addr q) lam) (q.1, !q.2) with hL0
  have hF : portSegsW segs (q.1, !q.2) = (S.map fun s => (s.1, !s.2)).reverse := portSegsW_flip segs q
  have hpl : pl lam q = mr.afterSegs P L0 (portSegsW segs (q.1, !q.2)) := by
    have e := hPL (permLift (portPermL outP addr q) lam) (q.1, !q.2) (List.replicate (segs q.1).length 1)
      (by simp)
    simp only [Bool.not_not, permLift, mul_inv_cancel_left] at e
    rw [← e, mr.termLetters_runSel_segs P segs (q.1, !q.2) (List.replicate (segs q.1).length (1 : mr.M)) rfl
      (by rw [hF]; simp [hlen, hn])]
    rfl
  have hsplit : (S.map fun s => (s.1, !s.2)).reverse =
      ((S.drop (n - i)).map fun s => (s.1, !s.2)).reverse ++ ((S.take (n - i)).map fun s => (s.1, !s.2)).reverse := by
    rw [← List.reverse_append, ← List.map_append, List.take_append_drop]
  have htake : ((S.map fun s => (s.1, !s.2)).reverse).take i = ((S.drop (n - i)).map fun s => (s.1, !s.2)).reverse := by
    rw [hsplit, List.take_left' (by simp [hlen]; omega)]
  unfold runLiftL
  rw [hF, htake, hpl, hF, hsplit, mr.afterSegs_append]
  set M := mr.afterSegs P L0 ((List.map (fun s => (s.1, !s.2)) (List.drop (n - i) S)).reverse)
  have := mr.afterSegs_cancel P hS M (((S.take (n - i)).map fun s => (s.1, !s.2)).reverse)
  rw [List.map_reverse, map_flip_flip, List.reverse_reverse] at this
  exact this.symm

end CapCancelL

end SymPlGH.Record.Direct
