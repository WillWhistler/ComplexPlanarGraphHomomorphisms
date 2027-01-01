module

public import SymPlGH.Paper.Section14RecordPlusEntrySiteHoles
public import SymPlGH.Paper.Section14RecordPlusEvalSitesAlign

/-!
# The sites of the comparison of `D⁺` with its evaluation, node by node (Section 14.10; Lemma 14.37)

The sites of the comparison of the expansion `D⁺` with its evaluation expression (`siteFrom`) are computed node by
node from the nodes of the expressions (`pairNodeSites`), as the sites of the expansion are (`pubNodeSites`):

* a fixed tensor keeps the legs of its source and its occurrence, and reads its outputs by one reader layer (the sites
  of a chain of legs, `chainSrc`, `chainForced`);
* a detached tree has the island sites `isl` of its expansion and its evaluation (its island core after the reads of
  the bank wire, beside the identity of the empty word);
* a cup, an identity and a transport are the same in both expressions, kept as they are;
* every other node puts one context around the expressions of its arguments in both, and concatenates their sites
  (`siteFrom_fill`); at a rotation of a map a side that is a transport (`PlusCatalogue.sideConst`) is kept as it is
  (`rotSideSites`).

The private expression of a node is never a table (`evalNode_notTable`). Along the expressions of a record the sites
of every node with an expanding public expression are its sites of the comparison (`evalFrom_pairSites`), so at the
root (`siteFrom_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) {d : ℕ}

/-- The sites of `n` variables kept as they are. -/
def reflN (n : ℕ) : List (Option ℕ) × List (Option (Fin d)) := ((List.range n).map some, List.replicate n none)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (ws : WordProgram)
  (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))

/-- **The sites of a fixed tensor read at its outputs**: the legs of its source and its occurrence kept, its outputs
the sites of a chain of legs. -/
def fixedPairSites (i : ℕ) (u v : Word) : List (Option ℕ) × List (Option (Fin d)) :=
  catSites (reflN (CExpr.varKinds (Cat.readsAt ws (leg i 0) 0 u)).length)
    (catSites (reflN 1) (chainSrc (Cat.readsAt ws (leg i 0) u.length v),
      chainForced (Cat.readsAt ws (leg i 0) u.length v)))

open Classical in
/-- **The fixed expression of the side of a rotation**, where the side does not keep its expression (the transport
past the ports `D`): the side of a rotation at two different expressions, when the two agree. -/
def PlusCatalogue.sideConst (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) :
    Option (CExpr P.R.signature) :=
  if ok = true ∧ Cat.sideCore ws D wires tgtWires (.cup (0, false)) = Cat.sideCore ws D wires tgtWires (.cap (0, false))
  then some (Cat.sideCore ws D wires tgtWires (.cup (0, false))) else none

theorem sideCore_pair (D : List (ℕ × Bool)) (wires tgtWires : List Item) (x y : CExpr P.R.signature) :
    (Cat.sideCore ws D wires tgtWires x = x ∧ Cat.sideCore ws D wires tgtWires y = y) ∨
      Cat.sideCore ws D wires tgtWires x = Cat.sideCore ws D wires tgtWires y := by
  unfold PlusCatalogue.sideCore
  split <;> (try split) <;> (try split_ifs) <;> first | exact Or.inr rfl | exact Or.inl ⟨rfl, rfl⟩

/-- **The side of a rotation is its expression or its fixed expression.** -/
theorem sideE_eq_getD (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (x : CExpr P.R.signature) :
    Cat.sideE ws D ok wires tgtWires x = (Cat.sideConst ws D ok wires tgtWires).getD x := by
  unfold PlusCatalogue.sideE PlusCatalogue.sideConst
  cases ok with
  | false => simp
  | true =>
    simp only [if_true, true_and]
    by_cases h : Cat.sideCore ws D wires tgtWires (.cup (0, false)) =
        Cat.sideCore ws D wires tgtWires (.cap (0, false))
    · rw [if_pos ⟨rfl, h⟩, Option.getD_some]
      rcases sideCore_pair Cat ws D wires tgtWires (.cup (0, false)) (.cap (0, false)) with ⟨h1, h2⟩ | -
      · exact absurd (h1.symm.trans (h.trans h2)) (by intro e; cases e)
      · rcases sideCore_pair Cat ws D wires tgtWires x (.cup (0, false)) with ⟨-, hc⟩ | hxc
        · rcases sideCore_pair Cat ws D wires tgtWires (.cap (0, false)) x with ⟨h3, -⟩ | h4
          · exact absurd (hc.symm.trans (h.trans h3)) (by intro e; cases e)
          · rw [← h4, ← h]
        · exact hxc
    · rw [if_neg (fun hh => h hh.2), Option.getD_none]
      rcases sideCore_pair Cat ws D wires tgtWires (.cup (0, false)) (.cap (0, false)) with ⟨-, -⟩ | h'
      · rcases sideCore_pair Cat ws D wires tgtWires x (.cup (0, false)) with ⟨hx, -⟩ | hxc
        · exact hx
        · rcases sideCore_pair Cat ws D wires tgtWires x (.cap (0, false)) with ⟨hx, -⟩ | hxa
          · exact hx
          · exact absurd (hxc.symm.trans hxa) h
      · exact absurd h' h

/-- **The sites of the side of a rotation**: the sites `o` of its expression, or its fixed expression kept as it
is. -/
def rotSideSites (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    (o : Option (List (Option ℕ) × List (Option (Fin d)))) : Option (List (Option ℕ) × List (Option (Fin d))) :=
  match Cat.sideConst ws D ok wires tgtWires with
  | some c => some (reflN (CExpr.varKinds c).length)
  | none => o

/-- **The sites of the comparison at one node**, from those of the earlier nodes and the public and the private
expressions of the node. -/
def pairNodeSites (legs : ℕ → Option (List Item × List Item))
    (envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d))))
    (pubE privE : Option (CExpr P.R.signature)) (i : ℕ) : ENode → Option (List (Option ℕ) × List (Option (Fin d)))
  | .fixed t s g => (Cat.fixed t (legWord ws s) (legWord ws g)).map fun _ =>
      fixedPairSites Cat leg ws i (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
  | .fixedMap t s g => (Cat.fixed t (legWord ws s) (legWord ws g)).map fun _ =>
      fixedPairSites Cat leg ws i (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
  | .detached _ _ => pubE.bind fun c => privE.map fun c' => isl c c'
  | .cup _ => some ([], [])
  | .ident _ => some ([], [])
  | .transport _ _ _ => some (reflN 1)
  | .rotMap tR tL j k =>
      (legs tR).bind fun lR => (legs tL).bind fun lL => (legs j).bind fun lJ =>
        (splitItems ws k lJ.2).bind fun cJ =>
          (splitItems ws ((itemsWord ws lR.1).length - k) lR.1).bind fun cR =>
            (splitItems ws ((itemsWord ws lL.1).length - k) lL.1).bind fun cL =>
              (splitItems ws k lL.2).bind fun cLt => (splitItems ws k lR.2).bind fun cRt =>
                (rotSideSites Cat ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2
                    (envS tL)).bind fun xL =>
                  (rotSideSites Cat ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2
                      (envS tR)).bind fun xR =>
                    (envS j).map fun xJ => catSites (catSites xL xR) xJ
  | .juxt a b => (envS a).bind fun x => (envS b).map fun y => catSites x y
  | .mtensor a b => (envS a).bind fun x => (envS b).map fun y => catSites x y
  | .placeCup _ a _ => envS a
  | .rotate a _ => envS a
  | .close a _ _ => envS a
  | .apply m a => (envS a).bind fun x => (envS m).map fun y => catSites x y
  | .mcomp a b => (envS a).bind fun x => (envS b).map fun y => catSites x y
  | .scalar _ a => envS a
  | .bend a _ => envS a

/-! ## Shapes -/

theorem notTable_readsAt (lg : ℕ → Letter → CExpr P.R.signature) : ∀ (off : ℕ) (w : Word),
    NotTable (Cat.readsAt ws lg off w)
  | _, [] => trivial
  | _, _ :: _ => trivial

theorem notTable_cupPorts : ∀ l : List (ℕ × Bool), NotTable (Cat.cupPorts ws l)
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: _ => trivial

/-- **The private expression of a node is never a table**, when those of the earlier nodes are none. -/
theorem evalNode_notTable (r : Record) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) (henv : ∀ j c, env j = some c → NotTable c) (i : ℕ) :
    ∀ (e : ENode) {c : CExpr P.R.signature}, evalNode Cat Ev K leg r legs env i e = some c → NotTable c := by
  intro e c h
  cases e with
  | scalar _ a => exact henv a c h
  | detached t w =>
      simp only [evalNode, evalIsland, Option.bind_eq_some_iff] at h
      obtain ⟨sg, -, h⟩ := h
      obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial
  | fixed t s g =>
      simp only [evalNode, evalFixed] at h
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial
  | fixedMap t s g =>
      simp only [evalNode, evalFixed] at h
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
      trivial
  | transport p w inv =>
      simp only [evalNode, PlusCatalogue.nodePlus] at h
      split at h
      · split_ifs at h <;> cases h <;> trivial
      · split_ifs at h <;> cases h <;> trivial
      · cases h
  | cup p => simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at h; subst h; trivial
  | ident p => simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at h; subst h; trivial
  | rotMap tR tL j k =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
      trivial
  | juxt a b =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨-, -, -, -, rfl⟩ := h
      trivial
  | mtensor a b =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨-, -, -, -, rfl⟩ := h
      trivial
  | placeCup p a n =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨-, -, -, -, -, -, rfl⟩ := h
      trivial
  | rotate a n =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨-, -, -, -, -, -, rfl⟩ := h
      trivial
  | close a n p =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := h
      trivial
  | apply m a =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨-, -, -, -, rfl⟩ := h
      trivial
  | mcomp a b =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨-, -, -, -, rfl⟩ := h
      trivial
  | bend a n =>
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨-, -, -, -, -, -, rfl⟩ := h
      trivial

/-! ## The comparison at one node -/

section Step

variable (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (L : ℕ → Prop)

/-- The holes of a context filled by a list of expressions, the identity of the empty word beyond it. -/
def holesOf (l : List (CExpr P.R.signature)) (k : ℕ) : CExpr P.R.signature := l.getD k (.identity (0, false))

theorem fill_sites (T : SiteTm P.R.signature) (l l' : List (CExpr P.R.signature))
    (sl : List (List (Option ℕ) × List (Option (Fin d)))) (hl : l.length = sl.length) (hl' : l'.length = sl.length)
    (h : ∀ k (hk : k < sl.length), (CExpr.expandVars X wsP (l[k]'(by omega))).isSome →
      siteFrom X wsP L isl (l[k]'(by omega)) (l'[k]'(by omega)) = sl[k])
    (hnt : T.NoTable (holesOf l')) (hE : (CExpr.expandVars X wsP (T.fill (holesOf l))).isSome) :
    siteFrom X wsP L isl (T.fill (holesOf l)) (T.fill (holesOf l')) =
      T.sites X wsP (fun k => sl.getD k ([], [])) := by
  refine siteFrom_fill X wsP L isl _ _ _ (fun k hk => ?_) T hnt hE
  by_cases hkl : k < sl.length
  · simp only [holesOf] at hk ⊢
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ hkl]
    rw [List.getD_eq_getElem _ _ (by omega)] at hk
    exact h k hkl hk
  · simp only [holesOf]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    unfold siteFrom
    rw [pairSites_eq]
    exact refl_of_varKinds_nil X wsP rfl

/-- A composite with a common right arm without variables has the sites of its left arms. -/
theorem siteFrom_comp_leaf {x x' W : CExpr P.R.signature} (hW : CExpr.varKinds W = []) (hx : NotTable x')
    (hE : (CExpr.expandVars X wsP (.comp x W)).isSome) :
    siteFrom X wsP L isl (.comp x W) (.comp x' W) = siteFrom X wsP L isl x x' := by
  rw [show CExpr.comp x W = (SiteTm.comp (.hole 0) (.leaf W)).fill (holesOf [x]) from rfl,
    show CExpr.comp x' W = (SiteTm.comp (.hole 0) (.leaf W)).fill (holesOf [x']) from rfl,
    fill_sites isl X wsP L (SiteTm.comp (.hole 0) (.leaf W)) [x] [x'] [siteFrom X wsP L isl x x'] rfl rfl
      (fun k hk _ => by rcases k with _ | k <;> simp at hk ⊢) ⟨hx, trivial, trivial⟩ hE]
  simp [SiteTm.sites, refl_of_varKinds_nil X wsP hW]

/-- The sites of a rotation: the sites of its argument. -/
theorem siteFrom_rot {x x' A B C D : CExpr P.R.signature} (hA : CExpr.varKinds A = []) (hB : CExpr.varKinds B = [])
    (hC : CExpr.varKinds C = []) (hD : CExpr.varKinds D = []) (hnA : NotTable A)
    (hE : (CExpr.expandVars X wsP (.comp A (.comp (.tensor B (.tensor x C)) D))).isSome) :
    siteFrom X wsP L isl (.comp A (.comp (.tensor B (.tensor x C)) D)) (.comp A (.comp (.tensor B (.tensor x' C)) D)) =
      siteFrom X wsP L isl x x' := by
  let T : SiteTm P.R.signature := .comp (.leaf A) (.comp (.tensor (.leaf B) (.tensor (.hole 0) (.leaf C))) (.leaf D))
  rw [show CExpr.comp A (.comp (.tensor B (.tensor x C)) D) = T.fill (holesOf [x]) from rfl,
    show CExpr.comp A (.comp (.tensor B (.tensor x' C)) D) = T.fill (holesOf [x']) from rfl,
    fill_sites isl X wsP L T [x] [x'] [siteFrom X wsP L isl x x'] rfl rfl
      (fun k hk _ => by rcases k with _ | k <;> simp at hk ⊢) ⟨hnA, trivial, trivial, ⟨trivial, trivial, trivial⟩,
        trivial⟩ hE]
  simp [T, SiteTm.sites, refl_of_varKinds_nil X wsP hA, refl_of_varKinds_nil X wsP hB,
    refl_of_varKinds_nil X wsP hC, refl_of_varKinds_nil X wsP hD]

/-- The sites of a bent argument: the sites of the argument. -/
theorem siteFrom_bend {x x' A B : CExpr P.R.signature} (hA : CExpr.varKinds A = []) (hB : CExpr.varKinds B = [])
    (hnA : NotTable A) (hE : (CExpr.expandVars X wsP (.comp A (.tensor B x))).isSome) :
    siteFrom X wsP L isl (.comp A (.tensor B x)) (.comp A (.tensor B x')) = siteFrom X wsP L isl x x' := by
  let T : SiteTm P.R.signature := .comp (.leaf A) (.tensor (.leaf B) (.hole 0))
  rw [show CExpr.comp A (.tensor B x) = T.fill (holesOf [x]) from rfl,
    show CExpr.comp A (.tensor B x') = T.fill (holesOf [x']) from rfl,
    fill_sites isl X wsP L T [x] [x'] [siteFrom X wsP L isl x x'] rfl rfl
      (fun k hk _ => by rcases k with _ | k <;> simp at hk ⊢) ⟨hnA, trivial, trivial, trivial⟩ hE]
  simp [T, SiteTm.sites, refl_of_varKinds_nil X wsP hA, refl_of_varKinds_nil X wsP hB]

/-- The sites of the rotation of a map: the sites of its three arguments. -/
theorem siteFrom_rotMap {xL xR xJ xL' xR' xJ' W1 A1 A2 A3 A4 A5 W2 : CExpr P.R.signature}
    (h1 : CExpr.varKinds W1 = []) (h2 : CExpr.varKinds A1 = []) (h3 : CExpr.varKinds A2 = [])
    (h4 : CExpr.varKinds A3 = []) (h5 : CExpr.varKinds A4 = []) (h6 : CExpr.varKinds A5 = [])
    (h7 : CExpr.varKinds W2 = []) (hW1 : NotTable W1)
    (hE : (CExpr.expandVars X wsP (.comp W1 (.comp (.tensor (.comp (.tensor A1 xL) (.tensor xR A2)) A3)
      (.comp (.tensor A4 (.tensor xJ A5)) W2)))).isSome)
    (sL sR sJ : List (Option ℕ) × List (Option (Fin d)))
    (hL : (CExpr.expandVars X wsP xL).isSome → siteFrom X wsP L isl xL xL' = sL)
    (hR : (CExpr.expandVars X wsP xR).isSome → siteFrom X wsP L isl xR xR' = sR)
    (hJ : (CExpr.expandVars X wsP xJ).isSome → siteFrom X wsP L isl xJ xJ' = sJ) :
    siteFrom X wsP L isl (.comp W1 (.comp (.tensor (.comp (.tensor A1 xL) (.tensor xR A2)) A3)
      (.comp (.tensor A4 (.tensor xJ A5)) W2)))
      (.comp W1 (.comp (.tensor (.comp (.tensor A1 xL') (.tensor xR' A2)) A3)
      (.comp (.tensor A4 (.tensor xJ' A5)) W2))) = catSites (catSites sL sR) sJ := by
  let T : SiteTm P.R.signature := .comp (.leaf W1) (.comp (.tensor (.comp (.tensor (.leaf A1) (.hole 0))
    (.tensor (.hole 1) (.leaf A2))) (.leaf A3)) (.comp (.tensor (.leaf A4) (.tensor (.hole 2) (.leaf A5))) (.leaf W2)))
  rw [show CExpr.comp W1 (.comp (.tensor (.comp (.tensor A1 xL) (.tensor xR A2)) A3)
      (.comp (.tensor A4 (.tensor xJ A5)) W2)) = T.fill (holesOf [xL, xR, xJ]) from rfl,
    show CExpr.comp W1 (.comp (.tensor (.comp (.tensor A1 xL') (.tensor xR' A2)) A3)
      (.comp (.tensor A4 (.tensor xJ' A5)) W2)) = T.fill (holesOf [xL', xR', xJ']) from rfl,
    fill_sites isl X wsP L T [xL, xR, xJ] [xL', xR', xJ'] [sL, sR, sJ] rfl rfl
      (fun k hk h => by
        rcases k with _ | _ | _ | k
        · exact hL h
        · exact hR h
        · exact hJ h
        · exact absurd hk (by simp))
      ⟨hW1, trivial, by simp [T, SiteTm.NoTable, SiteTm.fill, holesOf, NotTable]⟩ hE]
  simp [T, SiteTm.sites, refl_of_varKinds_nil X wsP h1, refl_of_varKinds_nil X wsP h2,
    refl_of_varKinds_nil X wsP h3, refl_of_varKinds_nil X wsP h4, refl_of_varKinds_nil X wsP h5,
    refl_of_varKinds_nil X wsP h6, refl_of_varKinds_nil X wsP h7]

/-- A chain of legs against one reader layer has the chain sites. -/
theorem siteFrom_readsAt_select (lg : ℕ → Letter → CExpr P.R.signature) (off : ℕ) (v : Word)
    (ls : List (Fin P.R.letters)) :
    siteFrom X wsP L isl (Cat.readsAt ws lg off v) (.select ls) =
      (chainSrc (Cat.readsAt ws lg off v), chainForced (Cat.readsAt ws lg off v)) := by
  unfold siteFrom
  cases v with
  | nil =>
      unfold pairSites
      rw [if_neg (by simp [PlusCatalogue.readsAt]), if_neg (by rintro ⟨l, s, t, e, h, -⟩; cases h)]
      simp [PlusCatalogue.readsAt, chainOrIsland]
  | cons a v =>
      unfold pairSites
      rw [if_neg (by simp [PlusCatalogue.readsAt]), if_neg (by rintro ⟨l, s, t, e, h, -⟩; cases h)]
      simp [PlusCatalogue.readsAt, chainOrIsland]

/-- **The sites of a fixed tensor read at its outputs.** -/
theorem siteFrom_fixed (i : ℕ) (k : Fin P.R.signature.coupons) (u v : Word)
    (hE : (CExpr.expandVars X wsP (Cat.wrapOcc ws (leg i 0) k u v)).isSome) :
    siteFrom X wsP L isl (Cat.wrapOcc ws (leg i 0) k u v)
        (.comp (Cat.readsAt ws (leg i 0) 0 u) (.comp (.occ k) (.select (v.map P.X.letterOf)))) =
      fixedPairSites Cat leg ws i u v := by
  let T : SiteTm P.R.signature := .comp (.leaf (Cat.readsAt ws (leg i 0) 0 u)) (.comp (.leaf (.occ k)) (.hole 0))
  have hu := (expandVars_comp_isSome X wsP hE).1
  rw [show Cat.wrapOcc ws (leg i 0) k u v = T.fill (holesOf [Cat.readsAt ws (leg i 0) u.length v]) from rfl,
    show CExpr.comp (Cat.readsAt ws (leg i 0) 0 u) (.comp (.occ k) (.select (v.map P.X.letterOf))) =
      T.fill (holesOf [.select (v.map P.X.letterOf)]) from rfl,
    fill_sites isl X wsP L T [Cat.readsAt ws (leg i 0) u.length v] [.select (v.map P.X.letterOf)] [(chainSrc (Cat.readsAt ws (leg i 0) u.length v),
      chainForced (Cat.readsAt ws (leg i 0) u.length v))] rfl rfl
      (fun k hk _ => by
        rcases k with _ | k
        · exact siteFrom_readsAt_select Cat ws isl X wsP L _ _ _ _
        · exact absurd hk (by simp))
      ⟨notTable_readsAt Cat ws _ _ _, trivial, trivial, trivial, trivial⟩ hE]
  simp only [T, SiteTm.sites, List.getD_cons_zero, fixedPairSites]
  rw [refl_of_expands X wsP hu]
  congr 2

/-- **The sites of the comparison at one node** are its sites `pairNodeSites`, given those of the earlier nodes. -/
theorem pairNodeSites_spec (r : Record) (legs : ℕ → Option (List Item × List Item))
    (env env' : ℕ → Option (CExpr P.R.signature)) (envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d))))
    (hnt : ∀ j c', env' j = some c' → NotTable c')
    (henv : ∀ j c c', env j = some c → env' j = some c' → (CExpr.expandVars X wsP c).isSome →
      envS j = some (siteFrom X wsP L isl c c')) (i : ℕ) :
    ∀ (e : ENode) {c c' : CExpr P.R.signature}, Cat.nodePlus r.program leg K legs env i e = some c →
      evalNode Cat Ev K leg r legs env' i e = some c' → (CExpr.expandVars X wsP c).isSome →
      pairNodeSites Cat leg r.program isl legs envS (some c) (some c') i e = some (siteFrom X wsP L isl c c') := by
  intro e c c' hc hc' hE
  cases e with
  | scalar _ a =>
      simp only [PlusCatalogue.nodePlus] at hc
      simp only [evalNode, PlusCatalogue.nodePlus] at hc'
      exact henv a c c' hc hc' hE
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at hc'
      subst hc hc'
      simp only [pairNodeSites, siteFrom, pairSites_eq]
      rw [refl_of_varKinds_nil X wsP rfl]
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at hc'
      subst hc hc'
      simp only [pairNodeSites, siteFrom, pairSites_eq]
      rw [refl_of_varKinds_nil X wsP rfl]
  | transport p w inv =>
      have he : Cat.nodePlus r.program leg K legs env' i (.transport p w inv) =
          Cat.nodePlus r.program leg K legs env i (.transport p w inv) := rfl
      have hcc : c' = c := by
        have := hc'
        simp only [evalNode] at this
        rw [he, hc] at this
        exact (Option.some.inj this).symm
      subst hcc
      simp only [pairNodeSites, siteFrom, pairSites_eq]
      rw [refl_of_expands X wsP hE]
      have h1 : (CExpr.varKinds c').length = 1 := by
        simp only [PlusCatalogue.nodePlus] at hc
        split at hc
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · split_ifs at hc <;> cases hc <;> simp [CExpr.varKinds]
        · cases hc
      rw [h1]
      rfl
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      obtain ⟨hEx, hEy⟩ := expandVars_tensor_isSome X wsP hE
      simp only [pairNodeSites, henv a x x' hx hx' hEx, henv b y y' hy hy' hEy, Option.bind_some, Option.map_some]
      refine congrArg some ?_
      rw [show CExpr.tensor x y = (SiteTm.tensor (.hole 0) (.hole 1)).fill (holesOf [x, y]) from rfl,
        show CExpr.tensor x' y' = (SiteTm.tensor (.hole 0) (.hole 1)).fill (holesOf [x', y']) from rfl,
        fill_sites isl X wsP L (SiteTm.tensor (.hole 0) (.hole 1)) [x, y] [x', y']
          [siteFrom X wsP L isl x x', siteFrom X wsP L isl y y'] rfl rfl
          (fun k hk _ => by rcases k with _ | _ | k <;> simp at hk ⊢) ⟨trivial, trivial⟩ hE]
      rfl
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      obtain ⟨hEx, hEy⟩ := expandVars_tensor_isSome X wsP hE
      simp only [pairNodeSites, henv a x x' hx hx' hEx, henv b y y' hy hy' hEy, Option.bind_some, Option.map_some]
      refine congrArg some ?_
      rw [show CExpr.tensor x y = (SiteTm.tensor (.hole 0) (.hole 1)).fill (holesOf [x, y]) from rfl,
        show CExpr.tensor x' y' = (SiteTm.tensor (.hole 0) (.hole 1)).fill (holesOf [x', y']) from rfl,
        fill_sites isl X wsP L (SiteTm.tensor (.hole 0) (.hole 1)) [x, y] [x', y']
          [siteFrom X wsP L isl x x', siteFrom X wsP L isl y y'] rfl rfl
          (fun k hk _ => by rcases k with _ | _ | k <;> simp at hk ⊢) ⟨trivial, trivial⟩ hE]
      rfl
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      obtain ⟨hEx, hEy⟩ := expandVars_comp_isSome X wsP hE
      simp only [pairNodeSites, henv a x x' hx hx' hEx, henv m y y' hy hy' hEy, Option.bind_some, Option.map_some]
      refine congrArg some ?_
      rw [show CExpr.comp x y = (SiteTm.comp (.hole 0) (.hole 1)).fill (holesOf [x, y]) from rfl,
        show CExpr.comp x' y' = (SiteTm.comp (.hole 0) (.hole 1)).fill (holesOf [x', y']) from rfl,
        fill_sites isl X wsP L (SiteTm.comp (.hole 0) (.hole 1)) [x, y] [x', y']
          [siteFrom X wsP L isl x x', siteFrom X wsP L isl y y'] rfl rfl
          (fun k hk _ => by rcases k with _ | _ | k <;> simp at hk ⊢) ⟨hnt a x' hx', trivial, trivial⟩ hE]
      rfl
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      obtain ⟨x', hx', y', hy', rfl⟩ := hc'
      obtain ⟨hEx, hEy⟩ := expandVars_comp_isSome X wsP hE
      simp only [pairNodeSites, henv a x x' hx hx' hEx, henv b y y' hy hy' hEy, Option.bind_some, Option.map_some]
      refine congrArg some ?_
      rw [show CExpr.comp x y = (SiteTm.comp (.hole 0) (.hole 1)).fill (holesOf [x, y]) from rfl,
        show CExpr.comp x' y' = (SiteTm.comp (.hole 0) (.hole 1)).fill (holesOf [x', y']) from rfl,
        fill_sites isl X wsP L (SiteTm.comp (.hole 0) (.hole 1)) [x, y] [x', y']
          [siteFrom X wsP L isl x x', siteFrom X wsP L isl y y'] rfl rfl
          (fun k hk _ => by rcases k with _ | _ | k <;> simp at hk ⊢) ⟨hnt a x' hx', trivial, trivial⟩ hE]
      rfl
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      have hEx := (expandVars_comp_isSome X wsP hE).1
      simp only [pairNodeSites, henv a x x' hx hx' hEx]
      rw [siteFrom_comp_leaf isl X wsP L (by simp [CExpr.varKinds]) (hnt a x' hx') hE]
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := hc
      obtain ⟨x', hx', la', hla', cc', hcc', dd', hdd', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      rw [hdd] at hdd'; cases hdd'
      have hEx := (expandVars_comp_isSome X wsP hE).1
      simp only [pairNodeSites, henv a x x' hx hx' hEx]
      rw [siteFrom_comp_leaf isl X wsP L (by simp [CExpr.varKinds]) (hnt a x' hx') hE]
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      have hEx := (expandVars_tensor_isSome X wsP (expandVars_tensor_isSome X wsP (expandVars_comp_isSome X wsP
          (expandVars_comp_isSome X wsP hE).2).1).2).1
      simp only [pairNodeSites, henv a x x' hx hx' hEx]
      rw [siteFrom_rot isl X wsP L (by simp) (by simp) (by simp) (by simp [CExpr.varKinds])
        (notTable_cupPorts Cat r.program _) hE]
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := hc
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hc'
      rw [hla] at hla'; cases hla'
      rw [hcc] at hcc'; cases hcc'
      have hEx := (expandVars_tensor_isSome X wsP (expandVars_comp_isSome X wsP hE).2).2
      simp only [pairNodeSites, henv a x x' hx hx' hEx]
      rw [siteFrom_bend isl X wsP L (by simp [CExpr.varKinds]) (by simp) (by trivial) hE]
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
      obtain ⟨xR, hR, xL, hL, xJ, hJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := hc
      obtain ⟨xR', hR', xL', hL', xJ', hJ', lR', hlR', lL', hlL', lJ', hlJ', cJ', hcJ', cR', hcR', cL', hcL',
        cLt', hcLt', cRt', hcRt', rfl⟩ := hc'
      rw [hlR] at hlR'; cases hlR'
      rw [hlL] at hlL'; cases hlL'
      rw [hlJ] at hlJ'; cases hlJ'
      rw [hcJ] at hcJ'; cases hcJ'
      rw [hcR] at hcR'; cases hcR'
      rw [hc_l] at hcL'; cases hcL'
      rw [hcLt] at hcLt'; cases hcLt'
      rw [hcRt] at hcRt'; cases hcRt'
      have e1 := expandVars_comp_isSome X wsP hE
      have e2 := expandVars_comp_isSome X wsP e1.2
      have e3 := expandVars_tensor_isSome X wsP e2.1
      have e4 := expandVars_comp_isSome X wsP e3.1
      have hxL := (expandVars_tensor_isSome X wsP e4.1).2
      have hxR := (expandVars_tensor_isSome X wsP e4.2).1
      have e5 := expandVars_comp_isSome X wsP e2.2
      have hxJ := (expandVars_tensor_isSome X wsP (expandVars_tensor_isSome X wsP e5.1).2).1
      have side : ∀ (t : ℕ) (wires tgt : List Item) {y y' : CExpr P.R.signature}, env t = some y → env' t = some y' →
          (CExpr.expandVars X wsP (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1))
            (cJ.1.all (itemIsNode r.program)) wires tgt y)).isSome →
          rotSideSites Cat r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires tgt
              (envS t) =
            some (siteFrom X wsP L isl (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1))
                (cJ.1.all (itemIsNode r.program)) wires tgt y)
              (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program)) wires tgt
                y')) := by
        intro t wires tgt y y' hy hy' hEy
        rw [sideE_eq_getD, sideE_eq_getD]
        rw [sideE_eq_getD] at hEy
        unfold rotSideSites
        cases hsc : Cat.sideConst r.program (dualPorts (Cat.ports r.program cJ.1)) (cJ.1.all (itemIsNode r.program))
            wires tgt with
        | none =>
            simp only [hsc, Option.getD_none] at hEy ⊢
            exact henv t y y' hy hy' hEy
        | some c =>
            simp only [hsc, Option.getD_some] at hEy ⊢
            unfold siteFrom
            rw [pairSites_eq, refl_of_expands X wsP hEy]
            rfl
      simp only [pairNodeSites, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt, Option.bind_some,
        side tL _ _ hL hL' hxL, side tR _ _ hR hR' hxR, henv j xJ xJ' hJ hJ' hxJ, Option.map_some]
      refine congrArg some ?_
      exact (siteFrom_rotMap isl X wsP L (by simp [CExpr.varKinds]) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp [CExpr.varKinds]) (by trivial) hE _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).symm
  | fixed t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc
      simp only [evalNode, evalFixed] at hc'
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hc'
      rw [hk] at hk'; cases hk'
      simp only [pairNodeSites, hk, Option.map_some]
      rw [siteFrom_fixed Cat leg r.program isl X wsP L i k _ _ hE]
  | fixedMap t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hc
      simp only [evalNode, evalFixed] at hc'
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hc'
      rw [hk] at hk'; cases hk'
      simp only [pairNodeSites, hk, Option.map_some]
      rw [siteFrom_fixed Cat leg r.program isl X wsP L i k _ _ hE]
  | detached t w =>
      simp only [evalNode, evalIsland, Option.bind_eq_some_iff] at hc'
      obtain ⟨sg, -, hic⟩ := hc'
      obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.mp hic
      have hfirst : ∃ a b, c = .comp a b ∧ NotTable a := by
        simp only [PlusCatalogue.nodePlus] at hc
        split at hc
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, PlusCatalogue.occAt] at hc
          obtain ⟨incl, ⟨kk, -, rfl⟩, -, -, -, -, -, -, -, -, rfl⟩ := hc
          exact ⟨_, _, rfl, trivial⟩
        · cases hc
      obtain ⟨a, b, rfl, ha⟩ := hfirst
      simp only [pairNodeSites, Option.bind_some, Option.map_some]
      refine congrArg some ?_
      unfold siteFrom pairSites
      rw [if_neg (fun h => by cases h), if_neg (by rintro ⟨l, s, t, e, h, -⟩; cases h)]
      rfl

/-! ## Along the expressions of a record -/

/-- **The expansion, the evaluation and the sites of the comparison of the nodes of an expression list**, written
after those of an earlier prefix. -/
def jointFrom (r : Record) (legs : ℕ → Option (List Item × List Item)) : ℕ →
    List (Option (CExpr P.R.signature)) × List (Option (CExpr P.R.signature)) ×
      List (Option (List (Option ℕ) × List (Option (Fin d)))) → List ENode →
    List (Option (CExpr P.R.signature)) × List (Option (CExpr P.R.signature)) ×
      List (Option (List (Option ℕ) × List (Option (Fin d))))
  | _, acc, [] => acc
  | i, acc, e :: rest =>
      let cP := Cat.nodePlus r.program leg K legs (fun j => acc.1.getD j none) i e
      let cV := evalNode Cat Ev K leg r legs (fun j => acc.2.1.getD j none) i e
      jointFrom r legs (i + 1) (acc.1 ++ [cP], acc.2.1 ++ [cV],
        acc.2.2 ++ [pairNodeSites Cat leg r.program isl legs (fun j => acc.2.2.getD j none) cP cV i e]) rest

theorem jointFrom_fst (r : Record) (legs : ℕ → Option (List Item × List Item)) :
    ∀ (es : List ENode) (i : ℕ) acc,
      (jointFrom Cat Ev K leg isl r legs i acc es).1 = Cat.plusFrom r.program leg K legs i acc.1 es
  | [], _, _ => rfl
  | e :: es, i, acc => by
      simp only [jointFrom, PlusCatalogue.plusFrom]
      exact jointFrom_fst r legs es (i + 1) _

theorem jointFrom_snd (r : Record) (legs : ℕ → Option (List Item × List Item)) :
    ∀ (es : List ENode) (i : ℕ) acc,
      (jointFrom Cat Ev K leg isl r legs i acc es).2.1 = evalFrom Cat Ev K leg r legs i acc.2.1 es
  | [], _, _ => rfl
  | e :: es, i, acc => by
      simp only [jointFrom, evalFrom]
      exact jointFrom_snd r legs es (i + 1) _

theorem getD_append_last {α : Type} (l : List α) (a : α) (dflt : α) (j : ℕ) :
    (l ++ [a]).getD j dflt = if j < l.length then l.getD j dflt else if j = l.length then a else dflt := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2; rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

/-- **The sites of the comparison along the expressions of a record**: every node whose public expression expands has
its sites of the comparison. -/
theorem jointFrom_sites (r : Record) (legs : ℕ → Option (List Item × List Item)) :
    ∀ (es : List ENode) (i : ℕ) acc, acc.1.length = acc.2.2.length → acc.2.1.length = acc.2.2.length →
      (∀ j c', acc.2.1.getD j none = some c' → NotTable c') →
      (∀ j c c', acc.1.getD j none = some c → acc.2.1.getD j none = some c' →
        (CExpr.expandVars X wsP c).isSome → acc.2.2.getD j none = some (siteFrom X wsP L isl c c')) →
      (∀ j c', (jointFrom Cat Ev K leg isl r legs i acc es).2.1.getD j none = some c' → NotTable c') ∧
      ∀ j c c', (jointFrom Cat Ev K leg isl r legs i acc es).1.getD j none = some c →
        (jointFrom Cat Ev K leg isl r legs i acc es).2.1.getD j none = some c' →
        (CExpr.expandVars X wsP c).isSome →
        (jointFrom Cat Ev K leg isl r legs i acc es).2.2.getD j none = some (siteFrom X wsP L isl c c')
  | [], _, _, _, _, hnt, hs => ⟨hnt, hs⟩
  | e :: es, i, acc, h1, h2, hnt, hs => by
      simp only [jointFrom]
      refine jointFrom_sites r legs es (i + 1) _ (by simp [h1]) (by simp [h2]) ?_ ?_
      · intro j c' hj
        simp only at hj
        rw [getD_append_last] at hj
        split_ifs at hj with ha hb
        · exact hnt j c' hj
        · exact evalNode_notTable Cat Ev K leg r legs _ hnt i e hj
      · intro j c c' hj hj' hE
        simp only at hj hj' ⊢
        rw [getD_append_last] at hj hj' ⊢
        by_cases ha : j < acc.2.2.length
        · rw [if_pos (by omega)] at hj
          rw [if_pos (by omega)] at hj'
          rw [if_pos ha]
          exact hs j c c' hj hj' hE
        · by_cases hb : j = acc.2.2.length
          · rw [if_neg (by omega), if_pos (by omega)] at hj
            rw [if_neg (by omega), if_pos (by omega)] at hj'
            rw [if_neg ha, if_pos hb, hj, hj']
            exact pairNodeSites_spec Cat Ev K leg isl X wsP L r legs _ _ _ hnt hs i e hj hj' hE
          · rw [if_neg (by omega), if_neg (by omega)] at hj
            cases hj

/-- **The sites of the comparison of `D⁺` with its evaluation at the root of a record**, read off the joint
recursion. -/
theorem siteFrom_root (r : Record) (legs : ℕ → Option (List Item × List Item))
    {c c' : CExpr P.R.signature}
    (hc : (Cat.plusFrom r.program leg K legs 0 [] r.exprs).getD r.rootNode none = some c)
    (hc' : (evalFrom Cat Ev K leg r legs 0 [] r.exprs).getD r.rootNode none = some c')
    (hE : (CExpr.expandVars X wsP c).isSome) :
    (jointFrom Cat Ev K leg isl r legs 0 ([], [], []) r.exprs).2.2.getD r.rootNode none =
      some (siteFrom X wsP L isl c c') := by
  have H := jointFrom_sites Cat Ev K leg isl X wsP L r legs r.exprs 0 ([], [], []) rfl rfl
    (fun j c' h => by simp at h) (fun j c c' h => by simp at h)
  refine H.2 r.rootNode c c' ?_ ?_ hE
  · rw [jointFrom_fst]; exact hc
  · rw [jointFrom_snd]; exact hc'

end Step

end SymPlGH.Paper.Section14Record
