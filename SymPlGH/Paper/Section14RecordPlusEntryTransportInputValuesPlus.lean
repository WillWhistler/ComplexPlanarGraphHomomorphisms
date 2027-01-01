module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesSuffix
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValues
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStartChains
public import SymPlGH.Paper.Section14RecordPlusRunsChainExtraStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainLetterWalk

/-!
# The letter-wise values of the input references of the transports of `D⁺` (Section 14.10,
Lemmas 14.46 and 14.47; proof of Lemma 14.23)

At a transport of `D⁺` at the leaf `o` with the source node `.cat x y`, the input reference reads the travelling word
`Y` of `x` and a fresh letter of the current. Every letter of it is joined to the reader of the start of its run, at
the source letter of the table where it stands, by a chain of letters whose transport follows its value:

* a fresh letter at the source letter `k` (the current, or `Y` of one letter), labelled by the start of the run
  through `(o, k)` and valued by the chain to it (`Record.srcWalk_sound`, `srcStart_chain`);
* a letter of `x = q` or of `x` the dual of `q`, for a flattened node `q` whose occurrence `⟨o, 0, 0, b⟩` at the
  source is a root of its ribbon, valued by the member of that occurrence times the values of its decorations
  (`namesAt_transport`, as at the bends, Lemma 14.47).

So the input reference has its letter-wise values at the source letters (`srcChains_plus`), the hypothesis of
`transportInputs_letterVals`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The start of the run through a source letter carries a variable, its label, with a chain to the letter.** -/
theorem Record.srcWalk_sound {o k : ℕ} {x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : Record.srcWalk Cat K r o k = some (x₀, steps)) :
    (x₀, Record.startLabel Cat K r x₀) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps (o, k) := by
  unfold Record.srcWalk at h
  obtain ⟨w, hw, hn⟩ := Option.bind_eq_some_iff.mp h
  exact Record.normStart_sound (Record.letterWalk_sound hw).2 hn

variable (Cat K r)

theorem Record.srcLab_fst {o k : ℕ} {x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : Record.srcWalk Cat K r o k = some (x₀, steps)) :
    (Record.srcLab Cat K r o k).1 = Record.startLabel Cat K r x₀ := by
  simp [Record.srcLab, Record.srcSeed, h]

theorem Record.srcSteps_eq {o k : ℕ} {x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : Record.srcWalk Cat K r o k = some (x₀, steps)) : Record.srcSteps Cat K r o k = steps := by
  simp [Record.srcSteps, h]

/-- **An occurrence of a flattened node at the source of a transport is a root of its ribbon**: at a crossing of the
tagged expansion whose source, read forwards, is the concatenation of `x` with a letter, where `x` is the flattened node
`q` (`b = false`) or its dual (`b = true`), the occurrence `⟨o, 0, 0, b⟩` of `q` is a direct root. -/
theorem mem_directRoots_transport {o l : ℕ} {s t : ℕ × Bool}
    (he : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0) (hs2 : s.2 = false)
    {x x' : ℕ} (hs : (Record.tws Cat K r).getD s.1 .empty = .cat x x') (hxs : x < s.1) (hn0 : Cat.n0 r.program ≤ s.1)
    {q : ℕ} {b : Bool} (hq : q < Cat.n0 r.program)
    (hx : (b = false ∧ x = q) ∨ (b = true ∧ (Record.tws Cat K r).getD x .empty = .dual q ∧ q < x ∧
      Cat.n0 r.program ≤ x)) :
    (⟨o, 0, 0, b⟩ : OccBlock) ∈ Record.directRoots Cat K r q := by
  have hp : leafPorts (Record.tws Cat K r) (CExpr.table (S := P.R.signature) l s t) =
      [(0, s), ((portWordAt (Record.tws Cat K r) s).length, t)] := rfl
  have hfx : ∀ f, x < f + 1 → (q, 0, b) ∈ flatRoots (Record.tws Cat K r) (Cat.n0 r.program) (f + 1) x := by
    intro f hf
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, hd, hqx, hnx⟩
    · simp [flatRoots, hq]
    · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      simp only [flatRoots, show ¬ x < Cat.n0 r.program by omega, ↓reduceIte, hd, hqx]
      simp [hq]
  have hroot : (q, 0, b) ∈ flatRoots (Record.tws Cat K r) (Cat.n0 r.program) (s.1 + 1) s.1 := by
    simp only [flatRoots, show ¬ s.1 < Cat.n0 r.program by omega, ↓reduceIte, hs, hxs]
    refine List.mem_append_left _ ?_
    obtain ⟨g, hg⟩ : ∃ g, s.1 = g + 1 := ⟨s.1 - 1, by omega⟩
    rw [hg]
    exact hfx g (by omega)
  unfold Record.directRoots
  refine List.mem_flatMap.mpr ⟨(o, CExpr.table l s t), he, ?_⟩
  rw [hp]
  refine List.mem_flatMap.mpr ⟨(0, s), List.mem_cons_self, ?_⟩
  refine List.mem_map.mpr ⟨(q, 0, b), List.mem_filter.mpr ⟨hroot, by simp⟩, ?_⟩
  simp [hs2]

variable (wl : ℕ → Word)
variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- **The names at the letters of the source of a transport** on a flattened node (Lemma 14.47): the letter
`j` of the port `(q, !b)`, read at the occurrence `⟨o, 0, 0, b⟩` of `q`, a direct root, is joined to the reader of the
start of its run by a chain of letters whose transport follows the member of the occurrence times the product of the
values of the decorations of the letter of `q` there. -/
theorem namesAt_transport (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) {o : ℕ} {q : ℕ} {b : Bool}
    (hX : q < Cat.n0 r.program) {C : Chain} (hC : Record.chainOfF Cat K r q = some C)
    (hN : NamesAt Cat wl K r TL hτ code (plusPasses (Record.tws Cat K r)) y startVal q)
    (hB : (⟨o, 0, 0, b⟩ : OccBlock) ∈ Record.directRoots Cat K r q) :
    ∀ j < Record.flen Cat K r q, ∃ x₀,
      (x₀, ((Record.plusDecoProgram Cat wl K r).word q |>.getD
        (if b then Record.flen Cat K r q - 1 - j else j) dfltDecoLetter).2.1.1) ∈
        varLetters (Record.plusD Cat K r) 0 0 ∧
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r))
        P.X (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y x₀ (o, j)
        (listHom hτ.act hτ.mul (Record.memberValD Cat K TL hτ code r y q ⟨o, 0, 0, b⟩ *
          Record.decoProd Cat K r TL hτ code y startVal
            ((Record.plusDecoProgram Cat wl K r).word q |>.getD
              (if b then Record.flen Cat K r q - 1 - j else j) dfltDecoLetter).2.2)) := by
  intro j hj
  have hp : (if b then Record.flen Cat K r q - 1 - j else j) < Record.flen Cat K r q := by
    split <;> omega
  obtain ⟨x₀, hv, hch⟩ := namesAt_occ Cat wl K r TL hτ code (plusPasses (Record.tws Cat K r)) htr hcov htyp hpass
    hσ hdualL hds hspec y startVal hX hC hN hB _ hp
  refine ⟨x₀, hv, ?_⟩
  have hbl : blockLetter (Record.tws Cat K r) q ⟨o, 0, 0, b⟩
      (if b then Record.flen Cat K r q - 1 - j else j) = (o, j) := by
    have hl : ((Record.tws Cat K r).word q).length = Record.flen Cat K r q := rfl
    unfold blockLetter
    simp only [hl, Prod.mk.injEq, true_and]
    cases b <;> simp <;> omega
  rw [hbl] at hch
  exact hch

/-- **A fresh letter at a source letter is reached along the chain from the start of its run** (Lemma
14.46): from the reader of the variable of the label `Record.srcLab o k`, the source letter `(o, k)` is
reached by a chain of letters whose transport follows the value of the chain `Record.srcValM o k`. -/
theorem srcStart_chain (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (y : List (Fin d)) {o k : ℕ} (hw : (Record.srcWalk Cat K r o k).isSome) :
    ∃ x₀, (x₀, (Record.srcLab Cat K r o k).1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r))
        P.X (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y x₀ (o, k)
        (listHom hτ.act hτ.mul (Record.srcValM Cat K r TL hτ code y o k)) := by
  obtain ⟨⟨x₀, steps⟩, h⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨hv, hch⟩ := Record.srcWalk_sound h
  refine ⟨x₀, by rw [Record.srcLab_fst Cat K r h]; exact hv, ?_⟩
  rw [Record.srcValM, Record.srcSteps_eq Cat K r h]
  exact pairChainOK_startChain Cat K r TL hτ code htr hcov hn0 htyp hpass hσ hdualL hds hspec y steps x₀ (o, k)
    hch (leafEntry_of_varLetters Cat K r TL hv)

/-- **The letter-wise values of the input reference of a transport of `D⁺` at its source letters** (Lemmas 14.46 and
14.47): after the decorated program `Pd ++ Pe` of `D⁺` with the input nodes of the
transports, the input reference of the transport at the word node `u` and the leaf `o` has its letter-wise values
(`SrcChains`) when the member is `1`, the decorations of the program take their values (`Record.decoValD`), and: when
`Y` has not one letter, `x` reads the port `(q, !b)` of a flattened node `q` with its names, whose occurrence
`⟨o, 0, 0, b⟩` is a direct root, and the decoration of `Y` takes the member of that occurrence (`Record.srcValY`)
(for `Y` of at least two letters; an empty `Y` has no letter);
when `Y` has one letter, its fresh letter is labelled and its decoration valued by the start of the run through
`(o, 0)`; the fresh letter of the current likewise at `(o, |Y|)`. -/
theorem srcChains_plus (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
    (hflat : Cat.flat r.program = flatD wl r.program)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (Pe : DecoProgram) (trL : ℕ)
    (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (m : ℕ) (hm : pv m = 1)
    (hleafD : ∀ h ∈ (Record.plusDecoProgram Cat wl K r ++ Pe).decos,
      pv h = Record.decoValD Cat K TL hτ code r y startVal h)
    {u o : ℕ} {s t : ℕ × Bool} {x x' : ℕ}
    (he : (u, o, CExpr.table trL s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hs : (Record.tws Cat K r).getD s.1 .empty = .cat x x')
    (hx : x < (Record.plusDecoProgram Cat wl K r ++ Pe).length)
    (hPx : ((Record.plusDecoProgram Cat wl K r ++ Pe).word x).map Prod.fst = (Record.tws Cat K r).word x)
    (hYq : 2 ≤ ((Record.tws Cat K r).word x).length → ∃ (q : ℕ) (b : Bool) (C : Chain), q < Cat.n0 r.program ∧
      Record.chainOfF Cat K r q = some C ∧
      NamesAt Cat wl K r TL hτ code (plusPasses (Record.tws Cat K r)) y startVal q ∧
      (⟨o, 0, 0, b⟩ : OccBlock) ∈ Record.directRoots Cat K r q ∧
      (Record.plusDecoProgram Cat wl K r ++ Pe).word x = decoWordAt (Record.plusDecoProgram Cat wl K r ++ Pe) q (!b) ∧
      pv ((Record.plusDecoProgram Cat wl K r ++ Pe).length + 5 * u + 1) =
        Record.srcValY Cat K r TL hτ code y q b o)
    (hY1 : ((Record.tws Cat K r).word x).length = 1 → (Record.srcWalk Cat K r o 0).isSome ∧
      (lab u o 0).1 = (Record.srcLab Cat K r o 0).1 ∧
      pv ((Record.plusDecoProgram Cat wl K r ++ Pe).length + 5 * u + 1) = Record.srcValM Cat K r TL hτ code y o 0)
    (hM : (Record.srcWalk Cat K r o ((Record.tws Cat K r).word x).length).isSome ∧
      (lab u o ((Record.tws Cat K r).word x).length).1 =
        (Record.srcLab Cat K r o ((Record.tws Cat K r).word x).length).1 ∧
      pv ((Record.plusDecoProgram Cat wl K r ++ Pe).length + 5 * u + 3) =
        Record.srcValM Cat K r TL hτ code y o ((Record.tws Cat K r).word x).length) :
    SrcChains hτ code P.X (Record.tws Cat K r) (plusPasses (Record.tws Cat K r))
      (Record.plusDecoProgram Cat wl K r ++ Pe ++ inSuffix (Record.tws Cat K r) trL
        (Record.plusDecoProgram Cat wl K r ++ Pe).length lab (Record.plusD Cat K r)) pv (Record.plusD Cat K r) y o
      ((Record.plusDecoProgram Cat wl K r ++ Pe).length + 5 * u + 4) m := by
  set Pd := Record.plusDecoProgram Cat wl K r with hPd
  refine srcChains_inSuffix hτ code P.X (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) pv trL (Pd ++ Pe) lab
    (Record.plusD Cat K r) y he hs hx hPx m ?_ ?_ ?_
  · intro h1 k hk
    have hxl : ((Pd ++ Pe).word x).length = ((Record.tws Cat K r).word x).length := by
      rw [← hPx, List.length_map]
    obtain ⟨q, b, C, hq, hC, hN, hB, hxw, hpvY⟩ := hYq (by omega)
    have hql := lt_length_plusDeco Cat wl K r hflat hq
    have hwq : (Pd ++ Pe).word q = Pd.word q := DecoProgram.word_append Pd Pe hql
    have hlq : (Pd.word q).length = Record.flen Cat K r q := length_word_plusDeco Cat wl K r hflat q
    have hkx : k < (decoWordAt (Pd ++ Pe) q (!b)).length := by rw [← hxw]; exact hk
    have hkq : k < Record.flen Cat K r q := by
      rw [length_decoWordAt] at hkx
      have : (Pd ++ Pe).len q = Record.flen Cat K r q := by
        show ((Pd ++ Pe).word q).length = _
        rw [hwq, hlq]
      omega
    obtain ⟨x₀, hv, hch⟩ := namesAt_transport Cat K r wl TL hτ code htr hcov htyp hpass hσ hdualL hds hspec y
      startVal hq hC hN hB k hkq
    have hsnd := decoWordAt_getD_snd (Pd ++ Pe) q (!b) (i := k) (by rw [hwq, hlq]; exact hkq)
    rw [hwq, hlq] at hsnd
    have hif : (if (!b) = true then k else Record.flen Cat K r q - 1 - k) =
        (if b then Record.flen Cat K r q - 1 - k else k) := by cases b <;> rfl
    rw [hif] at hsnd
    have hget : ((Pd ++ Pe).word x)[k] = (decoWordAt (Pd ++ Pe) q (!b))[k] := by simp only [hxw]
    have hsnd' : ((Pd ++ Pe).word x)[k].2 =
        ((Pd.word q).getD (if b then Record.flen Cat K r q - 1 - k else k) dfltDecoLetter).2 := by
      rw [hget, ← List.getD_eq_getElem _ portDflt hkx]
      exact hsnd
    refine ⟨x₀, ?_, ?_⟩
    · rw [show ((Pd ++ Pe).word x)[k].2.1.1 = (((Pd ++ Pe).word x)[k].2).1.1 from rfl, hsnd']
      exact hv
    · have hdec : decoPairU hτ.act hτ.mul pv ((Pd ++ Pe).word x)[k] =
          Record.decoProd Cat K r TL hτ code y startVal
            ((Pd.word q).getD (if b then Record.flen Cat K r q - 1 - k else k) dfltDecoLetter).2.2 := by
        unfold decoPairU Record.decoProd
        rw [← hsnd']
        congr 1
        refine List.map_congr_left fun h hh => hleafD h ?_
        refine mem_decos_of_decoWordAt (Pd ++ Pe) q (!b) _ ?_ h hh
        rw [hget]
        exact List.getElem_mem _
      rw [hm, one_mul, hpvY, hdec]
      exact hch
  · intro h1
    obtain ⟨hw, hlab, hpv⟩ := hY1 h1
    obtain ⟨x₀, hv, hch⟩ := srcStart_chain Cat K r TL hτ code htr hcov hn0 htyp hpass hσ hdualL hds hspec y hw
    refine ⟨x₀, by rw [hlab]; exact hv, ?_⟩
    rw [hm, one_mul, hpv]
    exact hch
  · obtain ⟨hw, hlab, hpv⟩ := hM
    obtain ⟨x₀, hv, hch⟩ := srcStart_chain Cat K r TL hτ code htr hcov hn0 htyp hpass hσ hdualL hds hspec y hw
    refine ⟨x₀, by rw [hlab]; exact hv, ?_⟩
    rw [hm, one_mul, hpv]
    exact hch

end SymPlGH.Paper.Section14Record
