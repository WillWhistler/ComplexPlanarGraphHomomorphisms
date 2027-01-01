module

public import SymPlGH.Paper.Section14PlusHidKeysLegsP
public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain

/-!
# The template of the keys of a map of a rotated form, as a program (Lemma 14.36)

The keys of the transport past the ports (`transFKeys`) are the readers after the ports, the last first
(`transFKeys_eq`); a side that is the transport has those keys, or none when it has no wire (`sideKeys_core`). So the
segment of the keys of a side (`sideSegK`) is read off whether the segment of its expression is its own tokens
(`sideSegK_eq_C`), and the template of the keys of a map of a rotated form is computed from the items of the earlier
nodes (`keyTemplateRotDyn`, `keyTemplateRotDyn_eq`) by the program `rotMapKTP` (`rotMapKTP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  natProgram natProgram_run revProgram revProgram_run lengthProgram lengthProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run isNatProgram isNatProgram_run notP notP_run
  subP subP_run)
open SymPlGH.Record.Direct.CoreProg (idxsProgram idxsProgram_run)

/-- **The keys of the transport past `n` ports from the port `off`**: the readers after the ports, the last first. -/
theorem transFKeys_eq (i : ℕ) (s : Bool) : ∀ (off n : ℕ),
    transFKeys i s off n = ((List.range n).reverse).map fun m => PlusVarKey.trans i s (off + m)
  | _, 0 => rfl
  | off, n + 1 => by
      rw [transFKeys, transFKeys_eq i s (off + 1) n, List.range_succ_eq_map, List.reverse_cons, List.map_append,
        List.map_reverse, List.map_reverse, List.map_map]
      simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem length_dualPorts (l : List (ℕ × Bool)) : (dualPorts l).length = l.length := by
  simp [dualPorts]

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A side that is the transport past the ports has the keys of the readers after the ports**, none when it has no
wire. -/
theorem sideKeys_core (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    (h : ok = true ∧ Cat.sideIsCore ws D wires tgtWires = true) :
    sideKeys Cat ws i s D ok wires tgtWires [] = if wires = [] then [] else transFKeys i s 0 D.length := by
  obtain ⟨hok, hc⟩ := h
  subst hok
  rcases wires with _ | ⟨it, _ | ⟨it', rest⟩⟩ <;> rcases tgtWires with _ | ⟨jt, _ | ⟨jt', rest'⟩⟩ <;>
    (try cases it) <;> (try cases jt) <;> simp [PlusCatalogue.sideIsCore, sideKeys] at hc ⊢
  rename_i a b
  rcases hw : Cat.wl a with _ | ⟨⟨N, _ | _⟩, _ | ⟨_, _⟩⟩ <;> simp [hw] at hc ⊢
  · simp [hc, length_dualPorts]
  · simp [hc]

/-- The tokens of the keys of the transport past `n` ports from the port `0`. -/
def transFTok (i : ℕ) (s : Bool) (n : ℕ) : List CToken :=
  ((List.range n).reverse).map fun m => (2, i, (m, s), (0, false))

theorem transFKeys_tok (i : ℕ) (s : Bool) (n : ℕ) : (transFKeys i s 0 n).map keyTok = transFTok i s n := by
  rw [transFKeys_eq, List.map_map]
  simp [transFTok, keyTok, Function.comp_def]

/-- **The segment of the keys of a side, from whether the side is the transport.** -/
def sideSegKC (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ) : Seg :=
  if (ok && Cat.sideIsCore ws D wires tgtWires) = true then
    .inl (if wires = [] then [] else transFTok i s D.length)
  else .inr t

theorem sideSegK_eq_C (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ) :
    sideSegK Cat ws i s D ok wires tgtWires t = sideSegKC Cat ws i s D ok wires tgtWires t := by
  unfold sideSegK sideSegKC
  by_cases h : ok = true ∧ Cat.sideIsCore ws D wires tgtWires = true
  · rw [ite_eq_left h, ite_eq_left (by simpa using h), sideKeys_core Cat ws i s D ok wires tgtWires h]
    split_ifs
    · rfl
    · rw [transFKeys_tok]
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

/-- **The template of the keys of a map of a rotated form from the items of the earlier nodes** and the lengths of the
words of the program. -/
def keyTemplateRotDyn (lens : List ℕ) (legsL : List (Option (List Item × List Item))) (i tR tL j k : ℕ) :
    Option (List Seg) :=
  some (((legsL.getD tR none).bind fun lR => (legsL.getD tL none).bind fun lL =>
      (legsL.getD j none).bind fun lJ =>
      (splitItemsC lens k lJ.2).bind fun cJ =>
        (splitItemsC lens ((lR.1.map (itemLen lens)).sum - k) lR.1).bind fun cR =>
          (splitItemsC lens ((lL.1.map (itemLen lens)).sum - k) lL.1).bind fun cL =>
            (splitItemsC lens k lL.2).bind fun cLt => (splitItemsC lens k lR.2).map fun cRt =>
              [sideSegKC Cat ws i false (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 tL,
                sideSegKC Cat ws i true (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 tR,
                .inr j]).getD [])

/-- **The template of the keys of a map of a rotated form is computed from the items of the earlier nodes.** -/
theorem keyTemplateRotDyn_eq (legsL : List (Option (List Item × List Item))) (i tR tL j k : ℕ) :
    keyTemplateRotDyn Cat ws (wordLens ws) legsL i tR tL j k =
      keyTemplate Cat ws leg K (fun a => legsL.getD a none) i (.rotMap tR tL j k) := by
  unfold keyTemplateRotDyn keyTemplate
  rcases legsL.getD tR none with _ | lR <;> rcases legsL.getD tL none with _ | lL <;>
    rcases legsL.getD j none with _ | lJ <;> simp only [Option.bind_none, Option.bind_some, Option.getD_none]
  simp only [← splitItems_eq, ← itemsWord_length]
  rcases splitItems ws k lJ.2 with _ | cJ <;> rcases splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with _ | cR <;>
    rcases splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with _ | cL <;>
    rcases splitItems ws k lL.2 with _ | cLt <;> rcases splitItems ws k lR.2 with _ | cRt <;>
    simp [sideSegK_eq_C]

/-! ## The programs -/

section Programs

variable {Cat} (CP : Cat.Programs) {Z : Type} {eZ : BitEncoding Z} (wsZ : Program Z WordProgram eZ programBits)
  (iZ : Program Z ℕ eZ NB)

/-- The tokens of the keys of the transport past the ports of a list, from the port `0`. -/
def transFTokP (s : Bool) (ps : Program Z (List (ℕ × Bool)) eZ RB) : Program Z (List CToken) eZ TB :=
  mapWithProgram (revProgram ((idxsProgram cportBits).comp ps))
    (hidKeyTokP (constant _ NB 2) (inProgram iZ) (entProgram NB) (constant _ NB 0) (constant _ BB s)
      (constant _ BB false))

@[simp] theorem transFTokP_run (s : Bool) (ps : Program Z (List (ℕ × Bool)) eZ RB) (z : Z) :
    (transFTokP iZ s ps).run z = transFTok (iZ.run z) s (ps.run z).length := by
  simp [transFTokP, transFTok, constant_run]

/-- **The segment of the keys of a side of a map of a rotated form**, from the bent items `items`, the wires of the
side `wires` and of its target `tgt`, and the node `t` of the given expression. -/
def sideSegKP (s : Bool) (items wires tgt : Program Z (List Item) eZ ItemsB) (t : Program Z ℕ eZ NB) :
    Program Z Seg eZ segBits :=
  ifProgram ((projectFirst BB _).comp (((injOutP segFieldsBits Seg.fields Seg.fields_injective :
      Program Seg (Bool × List CToken × ℕ) segBits segFieldsBits)).comp (sideSegP CP wsZ items wires tgt t)))
    (segInrP t)
    (segInlP (ifProgram (isNatProgram (lengthProgram wires) 0) (constant _ TB [])
      (transFTokP iZ s (portsP CP wsZ items))))

theorem sideSegKP_run (s : Bool) (items wires tgt : Program Z (List Item) eZ ItemsB) (t : Program Z ℕ eZ NB) (z : Z) :
    (sideSegKP CP wsZ iZ s items wires tgt t).run z =
      sideSegKC Cat (wsZ.run z) (iZ.run z) s (dualPorts (Cat.ports (wsZ.run z) (items.run z)))
        ((items.run z).all (itemIsNode (wsZ.run z))) (wires.run z) (tgt.run z) (t.run z) := by
  unfold sideSegKP sideSegKC
  rw [ifProgram_run]
  have hf : ((projectFirst BB (prodBitEncoding TB NB)).comp (((injOutP segFieldsBits Seg.fields Seg.fields_injective :
      Program Seg (Bool × List CToken × ℕ) segBits segFieldsBits)).comp (sideSegP CP wsZ items wires tgt t))).run z =
      (Seg.fields ((sideSegP CP wsZ items wires tgt t).run z)).1 := rfl
  rw [sideSegP_run] at hf
  unfold PlusCatalogue.sideSeg at hf
  by_cases h : (((items.run z).all (itemIsNode (wsZ.run z))) &&
      Cat.sideIsCore (wsZ.run z) (dualPorts (Cat.ports (wsZ.run z) (items.run z))) (wires.run z) (tgt.run z)) = true
  · rw [ite_eq_left h] at hf
    simp only [Seg.fields] at hf
    rw [ite_eq_right (by rw [hf]; simp), ite_eq_left h]
    simp [segInlP_run, length_dualPorts, lengthProgram_run, constant_run, List.length_eq_zero_iff]
  · rw [ite_eq_right h] at hf
    simp only [Seg.fields] at hf
    rw [ite_eq_left hf, ite_eq_right h]
    simp [segInrP_run]

end Programs

section RotMap

variable {Cat} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I} (ws : Program I WordProgram eI programBits)
  (lens : Program I (List ℕ) eI LNB) (legsL : Program I (List (Option (List Item × List Item))) eI LAccB)
  (e : Program I ENode eI enodeBits) (iP : Program I ℕ eI NB)

/-- **The template of the keys of a map of a rotated form**, as a program (`keyTemplateRotDyn`). -/
def rotMapKTP : Program I (Option (List Seg)) eI TmB :=
  (optionSome _).comp <| (optionGetD (listBitEncoding segBits) []).comp <|
  obindProgram (envLP legsL e 0) ([], []) <|
  obindProgram (inProgram (envLP legsL e 1)) ([], []) <|
  obindProgram (inProgram (inProgram (envLP legsL e 2))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram lens))) (inProgram (inProgram (inProgram (numP e 3)))) tgtE) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram lens))))
    (subP (sumLenP (inProgram (inProgram (inProgram (inProgram lens)))) (inProgram (inProgram (inProgram srcE)))) (inProgram (inProgram (inProgram (inProgram (numP e 3))))))
    (inProgram (inProgram (inProgram srcE)))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram (inProgram lens)))))
    (subP (sumLenP (inProgram (inProgram (inProgram (inProgram (inProgram lens))))) (inProgram (inProgram (inProgram srcE))))
      (inProgram (inProgram (inProgram (inProgram (inProgram (numP e 3)))))))
    (inProgram (inProgram (inProgram srcE)))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram lens)))))) (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (numP e 3)))))))
    (inProgram (inProgram (inProgram (inProgram tgtE))))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram lens)))))))
    (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (numP e 3))))))))
    (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram tgtE))))))) ([], []) <|
  let ws8 := inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB)
    (inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB) ws)))))))
  let e8 (k : ℕ) := inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (numP e k))))))))
  let i8 := inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB)
    (inProgram (eA := LegsB) (inProgram (eA := LegsB) (inProgram (eA := LegsB) iP)))))))
  let J := inProgram (inProgram (inProgram (inProgram srcE)))
  someSegsP (consP (sideSegKP CP ws8 i8 false J (inProgram (inProgram srcE)) (inProgram tgtE) (e8 1))
    (consP (sideSegKP CP ws8 i8 true J (inProgram (inProgram (inProgram srcE))) tgtE (e8 0))
      (singleProgram (segInrP (e8 2)))))

theorem rotMapKTP_run (x : I) {tR tL j k : ℕ} (he : e.run x = .rotMap tR tL j k) :
    (rotMapKTP CP ws lens legsL e iP).run x =
      keyTemplateRotDyn Cat (ws.run x) (lens.run x) (legsL.run x) (iP.run x) tR tL j k := by
  simp [rotMapKTP, keyTemplateRotDyn, he, ENode.fields, Option.map_eq_bind, sideSegKP_run, constant_run]

end RotMap

end SymPlGH.Paper.Section14Record
