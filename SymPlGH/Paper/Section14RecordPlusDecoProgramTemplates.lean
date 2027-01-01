module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramSides

/-!
# The templates of the nodes that read earlier nodes, as programs (Section 14.10)

A juxtaposition, a placing of a cup, a rotation, a closing, an application, a composition, a scalar and a bending
are the tokens of an earlier node with fixed tokens around them (`PlusCatalogue.nodeTemplate`). Their templates are
computed from the node, the items of the earlier nodes and the lengths of the words of the program (`dynTemplate`,
`dynTemplateP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run takeP takeP_run
  dropP dropP_run lengthProgram lengthProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run wordLens
  word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run ltP ltP_run isNatProgram isNatProgram_run notP notP_run)

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The template of a node that reads earlier nodes**, from the items `legsL` of all nodes and the lengths `lens` of
the words of the program; the template `loc` for every other node. -/
def dynTemplate (ws : WordProgram) (lens : List ℕ) (legsL : List (Option (List Item × List Item))) (e : ENode)
    (loc : Option (List Seg)) : Option (List Seg) :=
  match e with
  | .juxt a b => some [.inr a, .inr b, .inl [tensTok]]
  | .mtensor a b => some [.inr a, .inr b, .inl [tensTok]]
  | .placeCup p a n => (legsL.getD a none).bind fun la => (splitItemsC lens n la.2).map fun c =>
      [.inr a, .inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.1) ++ cupTok (Cat.flatAddr ws p, false) ::
        (idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.2) ++ [tensTok, tensTok, compTok]))]
  | .rotate a n => (legsL.getD a none).bind fun la => (splitItemsC lens n la.2).map fun c =>
      [.inl (cupPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws c.1)) ++
          idPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws c.1))), .inr a,
        .inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.1) ++ [tensTok, tensTok] ++
          capPortsT (Cat.emptyAddr ws) (Cat.ports ws c.1) ++
          idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.2 ++ Cat.ports ws c.1) ++ [tensTok, compTok, compTok])]
  | .close a n p => (legsL.getD a none).bind fun la => (splitItemsC lens n la.2).bind fun c =>
      (splitItemsC lens (2 * lens.getD p 0) c.2).map fun d =>
        [.inr a, .inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.1) ++ capTok (Cat.flatAddr ws p, true) ::
          (idPortsT (Cat.emptyAddr ws) (Cat.ports ws d.2) ++ [tensTok, tensTok, compTok]))]
  | .apply m a => some [.inr a, .inr m, .inl [compTok]]
  | .mcomp a b => some [.inr a, .inr b, .inl [compTok]]
  | .scalar _ a => some [.inr a]
  | .bend a n => (legsL.getD a none).bind fun la => (splitItemsC lens n la.1).map fun c =>
      [.inl (cupPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws c.1)) ++
          idPortsT (Cat.emptyAddr ws) (Cat.ports ws c.2) ++ [tensTok] ++
          idPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws c.1))), .inr a, .inl [tensTok, compTok]]
  | .fixed _ _ _ => loc
  | .cup _ => loc
  | .fixedMap _ _ _ => loc
  | .transport _ _ _ => loc
  | .detached _ _ => loc
  | .ident _ => loc
  | .rotMap tR tL j k => (legsL.getD tR none).bind fun lR => (legsL.getD tL none).bind fun lL =>
      (legsL.getD j none).bind fun lJ =>
      (splitItemsC lens k lJ.2).bind fun cJ =>
        (splitItemsC lens ((lR.1.map (itemLen lens)).sum - k) lR.1).bind fun cR =>
          (splitItemsC lens ((lL.1.map (itemLen lens)).sum - k) lL.1).bind fun cL =>
            (splitItemsC lens k lL.2).bind fun cLt => (splitItemsC lens k lR.2).map fun cRt =>
              [.inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws (cR.1 ++ cL.1)) ++
                  cupPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws cJ.1)) ++ [tensTok] ++
                  idPortsT (Cat.emptyAddr ws) (Cat.ports ws cR.1)),
                Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 tL,
                .inl [tensTok],
                Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 tR,
                .inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws cLt.2) ++ [tensTok, compTok] ++
                  idPortsT (Cat.emptyAddr ws) (Cat.ports ws cJ.1) ++ [tensTok] ++
                  idPortsT (Cat.emptyAddr ws) (dualPorts (Cat.ports ws cJ.1))), .inr j,
                .inl (idPortsT (Cat.emptyAddr ws) (Cat.ports ws cJ.1) ++ [tensTok, tensTok] ++
                  capPortsT (Cat.emptyAddr ws) (Cat.ports ws cJ.1) ++
                  idPortsT (Cat.emptyAddr ws) (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1) ++
                  [tensTok, compTok, compTok, compTok])]

/-- **The template of every node** from the items of all nodes and the template of the nodes that read no earlier
node. -/
theorem dynTemplate_eq (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (ws : WordProgram)
    (legsL : List (Option (List Item × List Item))) (i : ℕ) (e : ENode) :
    dynTemplate Cat ws (wordLens ws) legsL e (Cat.nodeTemplate ws leg K (fun j => legsL.getD j none) i e) =
      Cat.nodeTemplate ws leg K (fun j => legsL.getD j none) i e := by
  cases e <;> simp [dynTemplate, PlusCatalogue.nodeTemplate, splitItems_eq, word_length, itemsWord_length]

/-! ## The programs -/

section Programs

variable {X : Type} {eX : BitEncoding X}

/-- Some list of segments. -/
abbrev someSegsP (l : Program X (List Seg) eX (listBitEncoding segBits)) : Program X (Option (List Seg)) eX TmB :=
  (optionSome _).comp l

variable {Cat} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I} (ws : Program I WordProgram eI programBits)
  (lens : Program I (List ℕ) eI LNB) (legsL : Program I (List (Option (List Item × List Item))) eI LAccB)
  (e : Program I ENode eI enodeBits) (loc : Program I (Option (List Seg)) eI TmB)

/-- Two references and fixed tokens. -/
def twoRefsP (a b : ℕ) (t : List CToken) : Program I (Option (List Seg)) eI TmB :=
  someSegsP (consP (segInrP (numP e a)) (consP (segInrP (numP e b)) (singleProgram (segInlP (constant eI TB t)))))

/-- The template of a placing of a cup. -/
def placeTP : Program I (Option (List Seg)) eI TmB :=
  obindProgram (envLP legsL e 1) ([], [])
    (obindProgram (splitP (inProgram lens) (inProgram (numP e 2)) tgtE) ([], [])
      (someSegsP (consP (segInrP (inProgram (inProgram (numP e 1)))) (singleProgram (segInlP
        (appP (idPortsTP (emptyAddrP CP (inProgram (inProgram ws))) (portsP CP (inProgram (inProgram ws)) srcE))
          (consP (tokOn 4 ((flatAddrP CP (inProgram (inProgram ws)) (inProgram (inProgram (numP e 0)))).fanout (constant _ BB false)))
            (appP (idPortsTP (emptyAddrP CP (inProgram (inProgram ws))) (portsP CP (inProgram (inProgram ws)) tgtE))
              (constant _ TB [tensTok, tensTok, compTok])))))))))

/-- The template of a rotation. -/
def rotateTP : Program I (Option (List Seg)) eI TmB :=
  let ws2 := inProgram (eA := LegsB) (inProgram (eA := LegsB) ws)
  let e0 := emptyAddrP CP ws2
  let Y := portsP CP ws2 srcE
  obindProgram (envLP legsL e 0) ([], [])
    (obindProgram (splitP (inProgram lens) (inProgram (numP e 1)) tgtE) ([], [])
      (someSegsP (consP (segInlP (appP (cupPortsTP e0 (dualPortsP Y)) (idPortsTP e0 (dualPortsP Y))))
        (consP (segInrP (inProgram (inProgram (numP e 0))))
          (singleProgram (segInlP (appP (appP (appP (appP (idPortsTP e0 Y) (constant _ TB [tensTok, tensTok]))
            (capPortsTP e0 Y)) (idPortsTP e0 (appP (portsP CP ws2 tgtE) Y)))
              (constant _ TB [tensTok, compTok, compTok]))))))))

/-- The template of a closing. -/
def closeTP : Program I (Option (List Seg)) eI TmB :=
  obindProgram (envLP legsL e 0) ([], [])
    (obindProgram (splitP (inProgram lens) (inProgram (numP e 1)) tgtE) ([], [])
      (obindProgram (splitP (inProgram (inProgram lens))
          (inProgram (inProgram (addP (getDP (numP e 2) lens 0) (getDP (numP e 2) lens 0)))) tgtE) ([], [])
        (someSegsP (consP (segInrP (inProgram (inProgram (inProgram (numP e 0))))) (singleProgram (segInlP
          (appP (idPortsTP (emptyAddrP CP (inProgram (inProgram (inProgram ws)))) (portsP CP (inProgram (inProgram (inProgram ws))) (inProgram srcE)))
            (consP (tokOn 5 ((flatAddrP CP (inProgram (inProgram (inProgram ws))) (inProgram (inProgram (inProgram (numP e 2))))).fanout
                (constant _ BB true)))
              (appP (idPortsTP (emptyAddrP CP (inProgram (inProgram (inProgram ws)))) (portsP CP (inProgram (inProgram (inProgram ws))) tgtE))
                (constant _ TB [tensTok, tensTok, compTok]))))))))))

/-- The template of a bending. -/
def bendTP : Program I (Option (List Seg)) eI TmB :=
  let ws2 := inProgram (eA := LegsB) (inProgram (eA := LegsB) ws)
  let e0 := emptyAddrP CP ws2
  let Y := portsP CP ws2 srcE
  obindProgram (envLP legsL e 0) ([], [])
    (obindProgram (splitP (inProgram lens) (inProgram (numP e 1)) srcE) ([], [])
      (someSegsP (consP (segInlP (appP (appP (appP (cupPortsTP e0 (dualPortsP Y)) (idPortsTP e0 (portsP CP ws2 tgtE)))
          (constant _ TB [tensTok])) (idPortsTP e0 (dualPortsP Y))))
        (consP (segInrP (inProgram (inProgram (numP e 0)))) (singleProgram (segInlP (constant _ TB [tensTok, compTok])))))))

/-- The template of a rotation of a map. -/
def rotMapTP : Program I (Option (List Seg)) eI TmB :=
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
  let e0 := emptyAddrP CP ws8
  let J := inProgram (inProgram (inProgram (inProgram srcE)))
  let P := portsP CP ws8 J
  someSegsP (consP (segInlP (appP (appP (appP (idPortsTP e0 (portsP CP ws8 (appP (inProgram (inProgram (inProgram srcE)))
        (inProgram (inProgram srcE))))) (cupPortsTP e0 (dualPortsP P))) (constant _ TB [tensTok]))
      (idPortsTP e0 (portsP CP ws8 (inProgram (inProgram (inProgram srcE)))))))
    (consP (sideSegP CP ws8 J (inProgram (inProgram srcE)) (inProgram tgtE) (e8 1)) (consP (segInlP (constant _ TB [tensTok]))
    (consP (sideSegP CP ws8 J (inProgram (inProgram (inProgram srcE))) tgtE (e8 0)) (consP (segInlP
      (appP (appP (appP (appP (idPortsTP e0 (portsP CP ws8 (inProgram tgtE))) (constant _ TB [tensTok, compTok]))
        (idPortsTP e0 P)) (constant _ TB [tensTok])) (idPortsTP e0 (dualPortsP P))))
    (consP (segInrP (e8 2)) (singleProgram (segInlP
      (appP (appP (appP (appP (idPortsTP e0 P) (constant _ TB [tensTok, tensTok])) (capPortsTP e0 P))
        (idPortsTP e0 (appP (portsP CP ws8 (inProgram (inProgram (inProgram (inProgram tgtE))))) P)))
        (constant _ TB [tensTok, compTok, compTok, compTok]))))))))))

/-- **The template of a node that reads earlier nodes** (`dynTemplate`). -/
def dynTemplateP : Program I (Option (List Seg)) eI TmB :=
  ifProgram (isNatProgram (enodeTagP e) 2) (twoRefsP e 0 1 [tensTok]) <| ifProgram (isNatProgram (enodeTagP e) 11) (twoRefsP e 0 1 [tensTok]) <|
  ifProgram (isNatProgram (enodeTagP e) 3) (placeTP CP ws lens legsL e) <| ifProgram (isNatProgram (enodeTagP e) 4) (rotateTP CP ws lens legsL e) <|
  ifProgram (isNatProgram (enodeTagP e) 5) (closeTP CP ws lens legsL e) <| ifProgram (isNatProgram (enodeTagP e) 6) (twoRefsP e 1 0 [compTok]) <|
  ifProgram (isNatProgram (enodeTagP e) 7) (someSegsP (singleProgram (segInrP (numP e 1)))) <|
  ifProgram (isNatProgram (enodeTagP e) 12) (twoRefsP e 0 1 [compTok]) <|
  ifProgram (isNatProgram (enodeTagP e) 13) (bendTP CP ws lens legsL e) <| ifProgram (isNatProgram (enodeTagP e) 15) (rotMapTP CP ws lens legsL e) loc

theorem dynTemplateP_run (i : I) :
    (dynTemplateP CP ws lens legsL e loc).run i =
      dynTemplate Cat (ws.run i) (lens.run i) (legsL.run i) (e.run i) (loc.run i) := by
  have key : ∀ en, e.run i = en →
      (dynTemplateP CP ws lens legsL e loc).run i =
        dynTemplate Cat (ws.run i) (lens.run i) (legsL.run i) en (loc.run i) := by
    intro en h
    cases en <;>
      simp [dynTemplateP, enodeTagP, ifProgram_run, h, ENode.fields, dynTemplate, twoRefsP, placeTP, rotateTP, closeTP,
        bendTP, rotMapTP, Option.map_eq_bind, two_mul, constant_run, sideSegP_run]
  exact key _ rfl

end Programs

end SymPlGH.Paper.Section14Record
