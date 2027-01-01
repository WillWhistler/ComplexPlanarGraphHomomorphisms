module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTrSegsP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTrNestP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTableOK
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSegsOK
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoCost

/-!
# The transports of the walk as a program

See Section 14. At a transport node the walk reads the column of the
memoised handle, the transport with two bounded ends (`trUD`), and its output (`trOutB`), by one program
(`transportBlockP`): the key of the decorated input word is read off the oracle tokens of the inputs, the selected
letter of the bounded read off the first two turn slots and the new current of the port (`slotOne`); the column
unbends the bent transport (`unbendE`) whose nest is read off the tables of the pass of the stored values over the
program, computed at every visit (`stripPassProgram`), by the two passes over the segments of the port word (`trSegsProgram`,
`nestPortsProgram`, `nestValsProgram`), whose read cap is the loop over the keys of the segments (`capsProgram`), and whose identities are
the identity folds of the walk (`idFoldProgram`). On an environment holding the tables of the program the program reads the
memoised handle and its output (`transportBlock_ok`): this is the hypothesis `htrB` of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoProgram DecoNode Letter Word OExpr Forced dualLetter
  eraseDecorated decoNodeBits trW portWordAt)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The selected letter of the bounded read -/

section Slot

/-- **The selected letter of a bounded read at one selected slot**: the letter `c` at the slot, when it is a slot of
`c`. -/
def slotOne (c : Fin R.letters) (x : Σ a : Fin R.letters, Fin (R.readerCount a)) : SelWord R :=
  if hx : x.2.val < R.readerCount c then [⟨c, ⟨x.2.val, hx⟩⟩] else []

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)

/-- The slot selection of the turns of a selected word: the one-slot selection of its entry when it has length one,
empty otherwise. -/
theorem slotSel_selTurns (c : Fin R.letters) (w : SelWord R) (s₀ : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    slotSel c (selTurns hr w) = if w.length = 1 then slotOne c (w.getD 0 s₀) else [] := by
  rcases w with _ | ⟨x, _ | ⟨y, w⟩⟩
  · simp [selTurns, slotSel]
  · rfl
  · simp [selTurns, slotSel]

/-- The slot selection of the turns depends only on the first two entries of the selected word. -/
theorem slotSel_selTurns_take (c : Fin R.letters) (w : SelWord R) :
    slotSel c (selTurns hr (w.take 2)) = slotSel c (selTurns hr w) := by
  rcases w with _ | ⟨x, _ | ⟨y, w⟩⟩ <;> simp [selTurns, slotSel]

end Slot

/-! ## The program -/

section Program

/-- The dual of a letter as a program. -/
def dualLetterProgram : Program Letter Letter letterBits letterBits :=
  (projectFirst _ _).fanout (notP (projectSecond _ _))

/-- The dual letter program returns the dual letter. -/
@[simp] theorem dualLetterProgram_run (a : Letter) : dualLetterProgram.run a = dualLetter a := by
  simp [dualLetterProgram]

/-- The keys of the read cap of a travelling word against its dual word, as a program (`trCapKeys`). -/
def trCapKeysProgram : Program (List (ℕ × Bool × R.Perms)) (List (ℕ × Bool × R.Perms)) (listBitEncoding (segKeyBits R))
    (listBitEncoding (segKeyBits R)) :=
  (mapFramedList ((projectFirst _ _).fanout ((notP ((projectFirst _ _).comp (projectSecond _ _))).fanout
    ((projectSecond _ _).comp (projectSecond _ _))))).comp (reverseFramedList _)

/-- The program of the cap keys returns `trCapKeys`. -/
@[simp] theorem trCapKeysProgram_run (ks : List (ℕ × Bool × R.Perms)) : (trCapKeysProgram (R := R)).run ks = trCapKeys ks := by
  simp [trCapKeysProgram, trCapKeys]

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ) (hr : ∀ a, R.readerCount a ≤ d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt T)
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ)
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × R.Perms) Pt.LEntry (prodBitEncoding letterBits (prodBitEncoding NB permsBits))
    (plBits Pt LB))
  (idEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits Pt LB))
  (s₀ : Σ a : Fin R.letters, Fin (R.readerCount a)) (WG WI : ℕ)

local notation "X" => linBits T LB Gl d
local notation "I" => LIn T Gl d

/-- The key of the decorated input word of the frame. -/
def tbKeyProgram : Program I (Option (ℕ × R.Perms × Bool)) X (optionBitEncoding (key3Bits R)) :=
  refKeyProgram (lIrT T LB Gl d (lOff T LB Gl d))

/-- The node of the key. -/
def tbIP : Program I ℕ X NB := kJ (tbKeyProgram T LB Gl d)

/-- The orientation of the transport: the other orientation of the key. -/
def tbBP : Program I Bool X BB := notP (kB (tbKeyProgram T LB Gl d))

/-- The member of the transport: the member of the key moved back by the twist. -/
def tbGP : Program I R.Perms X permsBits :=
  (ofFiniteDomain (prodBitEncoding permsBits permsBits) permsBits fun p : R.Perms × R.Perms => p.1⁻¹ * p.2).comp
    ((lH T LB Gl d).fanout (kG (tbKeyProgram T LB Gl d)))

/-- The member of the transport moved by the twist. -/
def tbHGP : Program I R.Perms X permsBits :=
  (ofFiniteDomain (prodBitEncoding permsBits permsBits) permsBits fun p : R.Perms × R.Perms => p.1 * p.2).comp
    ((lH T LB Gl d).fanout (tbGP T LB Gl d))

/-- The number of letters of the travelling word: all but the last letter of the node. -/
def tbNYP : Program I ℕ X NB := subP (lenAtProgram T LB Gl d (tbIP T LB Gl d)) (constant _ NB 1)

/-- A reference token of the node of the key, as a program. -/
def tbRefProgram (g : Program I R.Perms X permsBits) (b : Program I Bool X BB) : Program I (List (Tok R)) X (termBits R) :=
  singleProgram (mkTok (constant _ NB 1) (constant _ swBits []) (tbIP T LB Gl d) g b)

/-- The tokens of the input of the transport, the node under its member in the orientation of the key. -/
def tbSigmaProgram : Program I (List (Tok R)) X (termBits R) :=
  tbRefProgram T LB Gl d (tbGP T LB Gl d) (notP (tbBP T LB Gl d))

/-- The tokens of the travelling word of the input. -/
def tbTakeYP : Program I (List (Tok R)) X (termBits R) :=
  (termTakeProgram R).comp ((lC T LB Gl d).fanout ((tbSigmaProgram T LB Gl d).fanout (tbNYP T LB Gl d)))

/-- The tokens of the current of the input. -/
def tbDropYP : Program I (List (Tok R)) X (termBits R) :=
  (termDropProgram R).comp ((lC T LB Gl d).fanout ((tbSigmaProgram T LB Gl d).fanout (tbNYP T LB Gl d)))

/-- The tokens of the moved current of the input. -/
def tbMoveDP : Program I (List (Tok R)) X (termBits R) :=
  termMoveProgram.comp ((lH T LB Gl d).fanout (tbDropYP T LB Gl d))

/-- The first two selected letters of a list of tokens. -/
def tbPrefix2Program (ts : Program I (List (Tok R)) X (termBits R)) : Program I (SelWord R) X swBits :=
  denPrefixProgram.comp ((((lC T LB Gl d).fanout (lSl T LB Gl d)).fanout ts).fanout
    (constant _ (listBitEncoding NB) [0, 1]))

/-- The segments of the port word of the node of the transport. -/
def tbSegsProgram : Program I (List (ℕ × Bool × R.Perms)) X (listBitEncoding (segKeyBits R)) :=
  trSegsProgram.comp ((lC T LB Gl d).fanout ((tbIP T LB Gl d).fanout ((tbHGP T LB Gl d).fanout
    ((tbBP T LB Gl d).fanout (constant _ NB 0)))))

/-- The current of the last letter of the port word of the node of the transport. -/
def tbNP : Program I ℕ X NB :=
  let nt := ntAtProgram T LB Gl (lRI T LB Gl d) (tbIP T LB Gl d)
  ifProgram (tbBP T LB Gl d) (lastCurProgram nt true) (lastCurProgram nt false)

/-- **The tables of the pass of the stored values over the program**, computed at the visit. -/
def tbTabsProgram : Program I (List (NTab Pt ℕ)) X (listBitEncoding (ntabBits Pt LB NB)) :=
  (stripPassProgram Pt LB letterBits NB Gl 1 trProgram dualLetterProgram (Program.identity slotBits) (Program.identity slotBits) gateEP
    idEP WG WI).comp (((lC T LB Gl d).fanout (lSl T LB Gl d)).fanout ((projectFirst _ _).comp (lC T LB Gl d)))

/-- **The stored values of the nest of the segments at every column.** -/
def tbNestProgram : Program I (Fin M.blocks → StripVal Pt) X (svColBits Pt LB) :=
  let tabs := tbTabsProgram T LB Gl d Pt trProgram gateEP idEP WG WI
  (nestValsProgram Pt LB NB Gl).comp (tabs.fanout ((nestPortsProgram Pt LB NB Gl).comp ((tabs.fanout (tbNP T LB Gl d)).fanout
    ((reverseFramedList _).comp (tbSegsProgram T LB Gl d)))))

/-- The new current of the port of the frame, at the letter map. -/
def tbCurLP : Program I (Fin R.letters) X (finBitEncoding R.letters) := clP.comp (curProgram T LB Gl d)

/-- **The selected letter of the bounded read**: the new current at the one slot of the first two turn slots. -/
def tbMP : Program I (SelWord R) X swBits :=
  let w := tbPrefix2Program T LB Gl d (orTP T LB Gl d)
  ifProgram (isNatProgram ((lengthFramedList slotBits).comp w) 1)
    ((ofFiniteDomain (prodBitEncoding (finBitEncoding R.letters) slotBits) swBits fun p => slotOne p.1 p.2).comp
      ((tbCurLP T LB Gl d clP).fanout (getDP (constant _ NB 0) w s₀)))
    (constant _ swBits [])

/-- The selected slot of the bounded read. -/
def tbM1Program : Program I (Σ a : Fin R.letters, Fin (R.readerCount a)) X slotBits :=
  getDP (constant _ NB 0) (tbMP T LB Gl d clP s₀) s₀

/-- The read-off of the bent transport at a column of the probe: the nest applied to the identity of the selected
letter, read at the one selected letter of the moved current. -/
def tbInnerProgram (c' : Fin M.blocks) : Program I T.Entry X (eBits T LB) :=
  let s2 := tbPrefix2Program T LB Gl d (tbMoveDP T LB Gl d)
  ifProgram (isNatProgram ((lengthFramedList slotBits).comp s2) 1)
    ((readEP Pt LB Rd).comp ((getDP (constant _ NB 0) s2 s₀).fanout ((constant _ (finBitEncoding M.blocks) c').fanout
      ((applyValProgram Pt LB).comp (((svColGetProgram Pt LB c').comp ((constant _ (finBitEncoding M.blocks) c').fanout
        (tbNestProgram T LB Gl d Pt trProgram gateEP idEP WG WI))).fanout
          (pColTableProgram Pt LB fun c₁ => idEP.comp ((tbM1Program T LB Gl d clP s₀).fanout ((constant _ permsBits 1).fanout
            (constant _ (finBitEncoding M.blocks) c₁)))))))))
    (constant _ (eBits T LB) none)

/-- **The bent transport at a column** (`bentED`). -/
def tbBentProgram (col : Fin M.blocks) : Program I T.Entry X (eBits T LB) :=
  (compEP T LB).comp (((finitePiGet (fun _ => eBits T LB) col).comp ((idFoldProgram T LB leafP LK).comp
    (((lId T LB Gl d).fanout (lH T LB Gl d)).fanout (tbDropYP T LB Gl d)))).fanout
      (colTableProgram T LB fun c' => tbInnerProgram T LB Gl d Pt Rd clP trProgram gateEP idEP s₀ WG WI c'))

/-- The tokens of the moved travelling word (`trYD`). -/
def tbYDP : Program I (List (Tok R)) X (termBits R) :=
  (termTakeProgram R).comp ((lC T LB Gl d).fanout ((tbRefProgram T LB Gl d (tbHGP T LB Gl d) (notP (tbBP T LB Gl d))).fanout
    (tbNYP T LB Gl d)))

/-- The tokens of the selected word on the dual of the travelling word (`trMirD`). -/
def tbMirProgram : Program I (List (Tok R)) X (termBits R) :=
  (termDropProgram R).comp ((lC T LB Gl d).fanout ((tbRefProgram T LB Gl d (tbHGP T LB Gl d) (tbBP T LB Gl d)).fanout
    (constant _ NB 1)))

/-- The tokens of the intermediate selected word of the unbending: the moved travelling word, the selected word on its
dual and the output of the transport. -/
def tbMuProgram : Program I (List (Tok R)) X (termBits R) :=
  let cat : Program I (List (Tok R)) X (termBits R) := singleProgram (constant _ (tokBits R) catTok)
  let out : Program I (List (Tok R)) X (termBits R) :=
    appP (appP (singleProgram (mkTok (constant _ NB 0) (tbMP T LB Gl d clP s₀) (constant _ NB 0)
      (constant _ permsBits default) (constant _ BB false))) (tbYDP T LB Gl d)) cat
  appP (appP (tbYDP T LB Gl d) (appP (appP (tbMirProgram T LB Gl d) out) cat)) cat

/-- **The column of the transport with two bounded ends** (`unbendE`). -/
def tbColProgram : Program I (Fin M.blocks → T.Entry) X (colBits T LB) :=
  let idY := (idFoldProgram T LB leafP LK).comp (((lId T LB Gl d).fanout (lH T LB Gl d)).fanout (tbTakeYP T LB Gl d))
  let nY := tbNYP T LB Gl d
  let idX := (idFoldProgram T LB leafP LK).comp (((lId T LB Gl d).fanout (constant _ permsBits 1)).fanout
    ((termDropProgram R).comp ((lC T LB Gl d).fanout ((tbMuProgram T LB Gl d clP s₀).fanout (addP nY nY)))))
  let cap := (capsProgram T LB Gl capFbP leafP LK).comp ((trCapKeysProgram.comp (tbSegsProgram T LB Gl d)).fanout
    ((constant _ permsBits (1 * 1)).fanout (lRI T LB Gl d)))
  colTableProgram T LB fun col => (compEP T LB).comp (((tensEP T LB).comp (idY.fanout
    (tbBentProgram T LB Gl d Pt Rd leafP LK clP trProgram gateEP idEP s₀ WG WI col))).fanout
      (colTableProgram T LB fun c' => (tensEP T LB).comp (cap.fanout ((finitePiGet (fun _ => eBits T LB) c').comp idX))))

/-- **The output of a transport**: the new current at the slot of its turn, then the travelling word of its moved
input. -/
def tbOutProgram : Program I (List (Tok R)) X (termBits R) :=
  let m : Program I ℕ X NB := subP (lenAtProgram T LB Gl d (sNodeProgram T LB Gl d)) (constant _ NB 1)
  let taken : Program I (List (Tok R)) X (termBits R) :=
    (termTakeProgram R).comp ((lC T LB Gl d).fanout ((mvProgram T LB Gl d).fanout m))
  appP (appP (singleProgram (mkTok (constant _ NB 0) (tbMP T LB Gl d clP s₀) (constant _ NB 0)
    (constant _ permsBits default) (constant _ BB false))) taken) (singleProgram (constant _ (tokBits R) catTok))

end Program

/-! ## The read cap of the unbending is the keyed read cap -/

section CapTest

variable {P : DecoProgram} {D : DecoReading R}

/-- **At the selected words of the unbending, the read cap of the keys of the segments is read at its keys**: the
input word of the cap is the moved travelling word followed by the selected word on its dual, which are the selected
words of the slots of the keys. -/
theorem cap_test (i : ℕ) (b : Bool) (g h : R.Perms) (m : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    (decoAlg P D).den ((decoAlg P D).cat (trYD P D i b g h) (trMirD P D i b g h)) =
        (decoAlg P D).den (capSegs (trCapKeys (trSegs P D i b (h * g)))) ∧
      (decoAlg P D).den ((decoAlg P D).take ((pw (eraseDecorated P) i b).dropLast.length +
          (pw (eraseDecorated P) i b).dropLast.length)
        ((decoAlg P D).cat (trYD P D i b g h) ((decoAlg P D).cat (trMirD P D i b g h) (trOutD P D i b g h m)))) =
        (decoAlg P D).den (DecoSel.move (1 * 1)⁻¹ (capSegs (trCapKeys (trSegs P D i b (h * g))))) := by
  have hY : (decoAlg P D).den (trYD P D i b g h) = (DecoSel.den P D (.ref i (h * g) (!b))).dropLast := by
    simp only [trYD, decoAlg, DecoSel.den_take, DecoSel.den_move, DecoSel.den_ref, List.length_dropLast,
      length_pw_erase]
    rw [List.dropLast_eq_take, List.length_map, length_decoWordAt, D.move_map_selOf]
  have hM : (decoAlg P D).den (trMirD P D i b g h) = (DecoSel.den P D (.ref i (h * g) b)).tail := by
    simp only [trMirD, decoAlg, DecoSel.den_drop, List.drop_one]
  have hcap : (decoAlg P D).den (capSegs (trCapKeys (trSegs P D i b (h * g)))) =
      (decoAlg P D).den (trYD P D i b g h) ++ (decoAlg P D).den (trMirD P D i b g h) := by
    rw [hY, hM, den_trSegs, den_trSegs_dual]
    simp only [capSegs, trCapKeys, decoAlg_den, DecoSel.den_catAll, List.map_append, List.flatten_append, List.map_map,
      List.map_reverse, List.reverse_reverse, Function.comp_def, Bool.not_not]
  have lY : ((decoAlg P D).den (trYD P D i b g h)).length = (pw (eraseDecorated P) i b).dropLast.length := by
    rw [hY, List.length_dropLast, length_den_ref, List.length_dropLast, length_pw_erase]
  have lM : ((decoAlg P D).den (trMirD P D i b g h)).length = (pw (eraseDecorated P) i b).dropLast.length := by
    rw [hM, List.length_tail, length_den_ref, List.length_dropLast, length_pw_erase]
  refine ⟨?_, ?_⟩
  · rw [hcap, (decoAlg P D).den_cat]
  · rw [mul_one, inv_one, DecoSel.move_one, hcap, (decoAlg P D).den_take, (decoAlg P D).den_cat,
      (decoAlg P D).den_cat, ← List.append_assoc]
    exact List.take_left' (by rw [List.length_append, lY, lM])

end CapTest

/-! ## The program reads the memoised handle -/

section Ok

variable {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {X : CompressedExpansion R.signature} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}
  {P : DecoProgram} {D : DecoReading R}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {hF : ∀ a, Forced R laws (letterCap a)} {T : EvenTables M hsize Λ val}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry} {trLabel : ℕ}
  {rr : Fin R.letters} {kc : Letter → Fin R.signature.coupons}
  {tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr]}
  {toutS : ∀ x M, R.signature.output ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) =
    [rr, X.letterOf x]}
  {isStrip : ℕ → Bool} {Pt : ProbeTables M hsize Λ val} {Rd : ReadTables Pt T}
  {gateE : Letter → ℕ → R.Perms → Pt.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry}
  {Or Ir : ℕ → DecoSel R R.Perms} {LB : LedgerOps Λ} {Gl : List ℕ} {K : ℕ} {env : WEnv T Gl d}
  {y : List (Fin d)} {c : CExpr R.signature} {lens : List ℕ} {vals : List R.Perms} {Ks : ℕ}
  {capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB)}
  {leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)} {LK : ℕ}
  {clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters)}
  {trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB}
  {gateEP : Program (Letter × ℕ × R.Perms) Pt.LEntry (prodBitEncoding letterBits (prodBitEncoding NB permsBits))
    (plBits Pt LB)}
  {idEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits Pt LB)}
  {s₀ : Σ a : Fin R.letters, Fin (R.readerCount a)} {WG WI : ℕ}

local notation "EK" =>
  evalKey laws X cl tr tp tin tout P D letterCup letterCap hF T couponOut carries leaf letterH rr kc tinS toutS

/-- **The column of the program is the transport with two bounded ends reading the table** at the key of the
decorated input word and the selected letter of the bounded read, on a base whose tables of the other line keys are read
by `lk` (`SegCtx`), with its slot data and the tables of the data of its nodes. -/
theorem tbCol_eq {lk : MemoKey R M.blocks → T.Entry}
    (hri : SegCtx X P D letterCup letterCap hF T couponOut carries leaf letterH Gl lk (env.2.1, DecoNode.empty) lens
      vals)
    (hsl : ∀ j, env.2.1.1.2.1.getD j emptySlots = wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hnodes : ∀ i, i < P.length → ntAt env.2.1.1.2.2.1 i = sumTab Gl (wordSum tr D (P.word i)))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hfbA : ∀ j b g h col, Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback X.letterOf letterCap hF (decoAlg P D) T couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    {leafCol : R.Perms → SelWord R → Fin M.blocks → T.Entry} (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, cw T LB (leafCol h s) ≤ LK * ((swBits (R := R)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col)
    (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI)
    (x : LIn T Gl d) (hxe : x.1 = env) {h : R.Perms} (hxh : x.2.2.2.2.2.1 = h)
    {i : ℕ} {gk : R.Perms} {fb : Bool} (hkey : (tbKeyProgram T LB Gl d).run x = some (i, gk, fb))
    {m : Σ a : Fin R.letters, Fin (R.readerCount a)} (hM : (tbMP T LB Gl d clP s₀).run x = [m]) :
    (tbColProgram T LB Gl d Pt Rd capFbP leafP LK clP trProgram gateEP idEP s₀ WG WI).run x =
      fun col => trUL X tr P D letterCap hF T couponOut carries leaf Pt Rd gateE idE P.length lk i (!fb)
        (h⁻¹ * gk) h m col := by
  funext col
  -- the fields of the key and of the context
  have hI : (tbIP T LB Gl d).run x = i := by simp [tbIP, hkey]
  have hBb : (tbBP T LB Gl d).run x = !fb := by simp [tbBP, hkey]
  have hGg : (tbGP T LB Gl d).run x = h⁻¹ * gk := by simp [tbGP, hkey, hxh]
  have hHG : (tbHGP T LB Gl d).run x = h * (h⁻¹ * gk) := by simp [tbHGP, hGg, hxh]
  have hCx : x.1.2.1.1.1 = (P, lens, vals) := by rw [hxe]; exact hri.ctx
  have hFits : DCtx.Fits x.1.2.1.1.1 D := by rw [hCx]; exact hri.fits
  have hSl : ∀ j, x.1.2.1.1.2.1.getD j emptySlots = wordSlots Ks D (P.word j) := by rw [hxe]; exact hsl
  have hIdT : x.1.2.1.1.2.2.2 = (env.2.1, DecoNode.empty).1.1.2.2.2 := by rw [hxe]
  have hRI : (lRI T LB Gl d).run x = (env.2.1, DecoNode.empty) := by simp [hxe]
  have hNY : (tbNYP T LB Gl d).run x = (pw (eraseDecorated P) i (!fb)).dropLast.length := by
    simp only [tbNYP, subP_run, lenAtProgram_run, hI, constant_run, hCx]
    rw [hri.lens_getD i, List.length_dropLast, length_pw_erase]
  -- the identity folds of the walk read the identities of the decorated program
  have idF : ∀ (h' : R.Perms) (S : DecoSel R R.Perms), NoDupRef S →
      (idFoldProgram T LB leafP LK).run ((x.1.2.1.1.2.2.2, h'), S.tokens) =
        fun c => idSelF P D T leaf P.length lk h' S c := fun h' S hS => by
    rw [hIdT]; exact idFoldProgram_seg hri leafP LK hleafP hleafW hleafCol h' S hS
  -- the input of the transport, its travelling word and its current
  have hσ₀ : NoDupRef (DecoSel.ref (R := R) i (h⁻¹ * gk) (!(!fb))) := trivial
  have hSig : (tbSigmaProgram T LB Gl d).run x = (DecoSel.ref (R := R) i (h⁻¹ * gk) (!(!fb))).tokens := by
    simp [tbSigmaProgram, tbRefProgram, hI, hGg, hBb, refTok]
  have hTakeY : (tbTakeYP T LB Gl d).run x = (DecoSel.take P D (pw (eraseDecorated P) i (!fb)).dropLast.length
      (DecoSel.ref (R := R) i (h⁻¹ * gk) (!(!fb)))).tokens := by
    simp only [tbTakeYP, Program.comp_run, Program.fanout_run, lC_run, hSig, hNY]
    rw [termTakeProgram_run D _ hFits _ hσ₀, hCx]
  have hDropY : (tbDropYP T LB Gl d).run x = (DecoSel.drop P D (pw (eraseDecorated P) i (!fb)).dropLast.length
      (DecoSel.ref (R := R) i (h⁻¹ * gk) (!(!fb)))).tokens := by
    simp only [tbDropYP, Program.comp_run, Program.fanout_run, lC_run, hSig, hNY]
    rw [termDropProgram_run D _ hFits _ hσ₀, hCx]
  have hσd := noDupRef_drop P D (pw (eraseDecorated P) i (!fb)).dropLast.length _ hσ₀
  have hσt := noDupRef_take P D (pw (eraseDecorated P) i (!fb)).dropLast.length _ hσ₀
  -- the selected letter of the bounded read
  have hM1 : (tbM1Program T LB Gl d clP s₀).run x = m := by simp [tbM1Program, hM]
  -- the segments, the current of the last letter and the tables of the pass
  have hSegs : (tbSegsProgram T LB Gl d).run x = trSegs P D i (!fb) (h * (h⁻¹ * gk)) := by
    simp only [tbSegsProgram, Program.comp_run, Program.fanout_run, lC_run, hI, hHG, hBb, constant_run]
    rw [trSegsProgram_run D _ hFits, hCx]
  have hN : i < P.length → (tbNP T LB Gl d).run x = lastCur (pw (eraseDecorated P) i (!fb)) := by
    intro hi
    have e : lastCurOfTab (ntAt env.2.1.1.2.2.1 i) (!fb) = lastCur (pw (eraseDecorated P) i (!fb)) := by
      rw [lastCur_pw tr D P i (!fb), hnodes i hi]
      cases (!fb) <;> rfl
    simp only [tbNP, ifProgram_run, hBb, hRI, ntAtProgram_run, lastCurProgram_run, hI]
    cases fb <;> simpa using e
  have hTabs : (tbTabsProgram T LB Gl d Pt trProgram gateEP idEP WG WI).run x =
      stripTabs Pt P D tr (fun x => dualLetter x) id id gateE idE 1 Gl P.length := by
    simp only [tbTabsProgram, Program.comp_run, Program.fanout_run, lC_run, lSl_run, projectFirst_run]
    have e := stripPassProgram_run (PT := Pt) (LB := LB) (eα := letterBits) (eπ := NB) (ports := Gl) (tC := 1)
      (nextPortP := trProgram) (wlP := dualLetterProgram) (sFP := Program.identity slotBits) (sDP := Program.identity slotBits)
      (gateEP := gateEP) (idEP := idEP) (WG := WG) (WI := WI) (nextPort := tr) (wl := fun x => dualLetter x)
      (sF := id) (sD := id) (gateE := gateE) (idE := idE) htrP hgate hid (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hG hGw hIw D hks (x.1.2.1.1.1, x.1.2.1.1.2.1) hFits (by rw [hCx]; exact hSl)
    rw [e, hCx]
  have hNest : ∀ c', (tbNestProgram T LB Gl d Pt trProgram gateEP idEP WG WI).run x c' =
      nestSegs Pt P D tr gateE idE (trSegs P D i (!fb) (h * (h⁻¹ * gk))).reverse
        (lastCur (pw (eraseDecorated P) i (!fb))) c' := by
    intro c'
    simp only [tbNestProgram, Program.comp_run, Program.fanout_run, hTabs, reverseFramedList_run, hSegs]
    rw [nestPortsProgram_run, nestValsProgram_run]
    by_cases hi : i < P.length
    · rw [hN hi]
      exact nestVals_eq Pt P D tr gateE idE Gl hG _
        (fun k hk => trSegs_lt_length P D i (!fb) _ k (List.mem_reverse.mp hk)) _ (hlast i hi (!fb)) c'
    · have e : trSegs P D i (!fb) (h * (h⁻¹ * gk)) = [] := by
        rw [trSegs, show P.node i = .empty from List.getD_eq_default _ _ (by omega)]
      rw [e]
      rfl
  -- the moved current and its first two selected letters
  set nY := (pw (eraseDecorated P) i (!fb)).dropLast.length
  set σ₀ : DecoSel R R.Perms := DecoSel.ref i (h⁻¹ * gk) (!(!fb))
  have hMove : (tbMoveDP T LB Gl d).run x = (DecoSel.move h (DecoSel.drop P D nY σ₀)).tokens := by
    simp only [tbMoveDP, Program.comp_run, Program.fanout_run, lH_run, hxh, hDropY, termMoveProgram_run, tokens_move]
  have hS2 : (tbPrefix2Program T LB Gl d (tbMoveDP T LB Gl d)).run x =
      (DecoSel.den P D (DecoSel.move h (DecoSel.drop P D nY σ₀))).take 2 := by
    simp only [tbPrefix2Program, Program.comp_run, Program.fanout_run, lC_run, lSl_run, constant_run, denPrefixProgram_run,
      hMove]
    rw [show ([0, 1] : List ℕ) = List.range 2 from rfl, hCx]
    exact denPrefix_tokens P D hks lens vals hri.fits _ hSl _ (noDupRef_move h _ hσd) 2
  -- the bent transport
  have hBent : (tbBentProgram T LB Gl d Pt Rd leafP LK clP trProgram gateEP idEP s₀ WG WI col).run x =
      bentED tr Pt T Rd P D gateE idE (lastCur (pw (eraseDecorated P) i (!fb)))
        (trSegs P D i (!fb) (h * (h⁻¹ * gk))).reverse (idSelF P D T leaf P.length lk) m h
        (DecoSel.drop P D nY σ₀) col := by
    simp only [tbBentProgram, Program.comp_run, Program.fanout_run, compEP_run, finitePiGet_run, lId_run, lH_run, hxh,
      hDropY, colTableProgram_run]
    rw [idF h _ hσd]
    unfold bentED
    refine congrArg₂ T.compE rfl (funext fun c' => ?_)
    simp only [tbInnerProgram, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, lengthFramedList_run, hS2,
      readEP_run, getDP_run, constant_run, applyValProgram_run, svColGetProgram_run, hNest, pColTableProgram_run, hM1, hid,
      decide_eq_true_eq, decoAlg_den, decoAlg_move]
    rcases DecoSel.den P D (DecoSel.move h (DecoSel.drop P D nY σ₀)) with _ | ⟨s, _ | ⟨s', rest⟩⟩ <;> simp
  -- the tokens of the intermediate selected word of the unbending
  have hYD : (tbYDP T LB Gl d).run x = (trYD P D i (!fb) (h⁻¹ * gk) h).tokens := by
    simp only [tbYDP, tbRefProgram, Program.comp_run, Program.fanout_run, lC_run, singleProgram_run, mkTok_run, constant_run,
      hI, hHG, hBb, notP_run, hNY]
    rw [show [((1 : ℕ), ([] : SelWord R), i, h * (h⁻¹ * gk), !(!fb))] =
      (DecoSel.ref (R := R) i (h * (h⁻¹ * gk)) (!(!fb))).tokens from rfl,
      termTakeProgram_run D _ hFits (DecoSel.ref (R := R) i (h * (h⁻¹ * gk)) (!(!fb))) trivial, hCx]
    rfl
  have hMir : (tbMirProgram T LB Gl d).run x = (trMirD P D i (!fb) (h⁻¹ * gk) h).tokens := by
    simp only [tbMirProgram, tbRefProgram, Program.comp_run, Program.fanout_run, lC_run, singleProgram_run, mkTok_run, constant_run,
      hI, hHG, hBb]
    rw [show [((1 : ℕ), ([] : SelWord R), i, h * (h⁻¹ * gk), !fb)] =
      (DecoSel.ref (R := R) i (h * (h⁻¹ * gk)) (!fb)).tokens from rfl,
      termDropProgram_run D _ hFits (DecoSel.ref (R := R) i (h * (h⁻¹ * gk)) (!fb)) trivial, hCx]
    rfl
  set μ : DecoSel R R.Perms := (decoAlg P D).cat (trYD P D i (!fb) (h⁻¹ * gk) h)
    ((decoAlg P D).cat (trMirD P D i (!fb) (h⁻¹ * gk) h) (trOutD P D i (!fb) (h⁻¹ * gk) h m))
  have hMu : (tbMuProgram T LB Gl d clP s₀).run x = μ.tokens := by
    simp only [tbMuProgram, appP_run, singleProgram_run, mkTok_run, constant_run, hM, hYD, hMir]
    rfl
  have hμ' : NoDupRef μ := ⟨noDupRef_take P D _ _ trivial, noDupRef_drop P D _ _ trivial, trivial,
    noDupRef_take P D _ _ trivial⟩
  -- the identity of the output of the unbending and the read cap
  have hIdX : (idFoldProgram T LB leafP LK).run ((x.1.2.1.1.2.2.2, 1), (termDropProgram R).run (x.1.2.1.1.1,
      ((tbMuProgram T LB Gl d clP s₀).run x, nY + nY))) = fun c => idSelF P D T leaf P.length lk 1
        ((decoAlg P D).drop (nY + nY) μ) c := by
    rw [hMu, termDropProgram_run D _ hFits _ hμ', hCx]
    exact idF 1 _ (noDupRef_drop P D _ _ hμ')
  have hct := cap_test (P := P) (D := D) i (!fb) (h⁻¹ * gk) h m
  rw [mul_one] at hct
  have hCap : (capsProgram T LB Gl capFbP leafP LK).run (trCapKeys (trSegs P D i (!fb) (h * (h⁻¹ * gk))),
      (1, (env.2.1, DecoNode.empty))) = fun c₁ =>
      capsCL X P D letterCap hF T couponOut carries leaf P.length lk (trCapKeys (trSegs P D i (!fb) (h * (h⁻¹ * gk))))
        1 ((decoAlg P D).take (nY + nY) μ)
        ((decoAlg P D).cat (trYD P D i (!fb) (h⁻¹ * gk) h) (trMirD P D i (!fb) (h⁻¹ * gk) h)) c₁ := by
    funext c₁
    rw [capsP_run hri leafP LK hleafP hleafW hleafCol capFbP hfbA]
    unfold capsCL
    rw [ite_eq_left hct]
  -- the unbending
  simp only [tbColProgram, colTableProgram_run, Program.comp_run, Program.fanout_run, compEP_run, tensEP_run, lId_run, lH_run,
    hxh, hTakeY, constant_run, trCapKeysProgram_run, hSegs, hRI, finitePiGet_run, lC_run, hNY, addP_run]
  rw [hBent, idF h _ hσt, hIdX]
  unfold trUL unbendE
  simp only [one_mul]
  rw [hCap]
  rfl

end Ok

end SymPlGH.Evaluation.Odd.Record.EvenProg
