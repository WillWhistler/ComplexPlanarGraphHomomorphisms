module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootShapeAt
public import SymPlGH.Paper.Section14RecordPlusEntryDecoTurns

/-!
# The caps of `D⁺` close old words (Section 14.10)

Every cap that the expansion `D⁺` of a well-typed covered record writes closes a port of the class `PortOK`: a port
below the leaves of the letters whose word has old names only (`capsOld_plusWith`). Outside the detached trees and
the fixed tensors this is `leavesOut_nodePlus`; the expansion of a fixed tensor writes no cap, and that of a detached
tree writes caps only in the inverse crossings of its colour with the strings of the nodes of its covered tree
(`leavesOut_treeMap`), which are ports of nodes of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Detached

variable {P : PlusData} {Cat : PlusCatalogue P} (ws : WordProgram)
  {island : CExpr P.R.signature → Bool} {Lf Core : CExpr P.R.signature → Prop}
  (Pok : ℕ × Bool → Prop)
  (hid : ∀ p, Lf (.identity p)) (hcup : ∀ p, Lf (.cup p)) (hocc : ∀ k, Lf (.occ k))
  (htab : ∀ l a b, Lf (.table l a b)) (hcapP : ∀ q, Pok q → Lf (.cap q))

namespace PlusCatalogue

include hid hcup htab hcapP in
/-- **The inverse crossing of a colour with a port of the class has its leaves with `Lf`.** -/
theorem leavesOut_crossPinv (s c : Bool) (p : ℕ × Bool) (hp : Pok p) :
    LeavesOut island Lf Core (Cat.crossPinv ws s c p) := by
  unfold PlusCatalogue.crossPinv PlusCatalogue.crossProgram
  exact LeavesOut.comp (LeavesOut.tensor (hcup _) (LeavesOut.tensor (hid _) (hid _)))
    (LeavesOut.comp (LeavesOut.tensor (hid _) (LeavesOut.tensor (htab _ _ _) (hid _)))
      (LeavesOut.tensor (hid _) (LeavesOut.tensor (hid _) (hcapP p hp))))

include hid hcup htab hcapP in
/-- **The crossing of a colour with ports of the class from their left has its leaves with `Lf`.** -/
theorem leavesOut_crossRight (s c : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Pok q) → LeavesOut island Lf Core (Cat.crossRight ws s c ps)
  | [], _ => hid _
  | p :: ps, h => by
      unfold PlusCatalogue.crossRight
      exact LeavesOut.comp
        (LeavesOut.tensor (leavesOut_crossPinv ws Pok hid hcup htab hcapP s c p (h p List.mem_cons_self))
          (leavesOut_idPorts ws hid _))
        (LeavesOut.tensor (hid _)
          (leavesOut_crossRight s c ps (fun q hq => h q (List.mem_cons_of_mem _ hq))))

include hid htab in
/-- **The crossing of a colour with ports from their right has its leaves with `Lf`.** -/
theorem leavesOut_crossLeftRev (s c : Bool) :
    ∀ ps : List (ℕ × Bool), LeavesOut island Lf Core (Cat.crossLeftRev ws s c ps)
  | [] => hid _
  | q :: rest => by
      unfold PlusCatalogue.crossLeftRev
      exact LeavesOut.comp (LeavesOut.tensor (leavesOut_idPorts ws hid _) (htab _ _ _))
        (LeavesOut.tensor (leavesOut_crossLeftRev s c rest) (hid _))

include hid htab in
theorem leavesOut_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) :
    LeavesOut island Lf Core (Cat.crossLeft ws s c ps) :=
  leavesOut_crossLeftRev ws hid htab s c _

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ i j o a, LeavesOut island Lf Core (leg i j o a))

include hid hocc hleg in
/-- **A local tensor with its legs has its leaves with `Lf`** when its legs have. -/
theorem leavesOut_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occAt ws leg i j k u v = some c → LeavesOut island Lf Core c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact LeavesOut.comp (leavesOut_readsAt Cat leg hid hleg ws i j 0 u)
        (LeavesOut.comp (hocc k) (leavesOut_readsAt Cat leg hid hleg ws i j _ v))

variable (hPflat : ∀ p b, p < ws.length → Pok (Cat.flatAddr ws p, b))

include hid hcup hocc htab hcapP hleg hPflat in
/-- **A covered listed readout with its absorbed crossings has its leaves with `Lf`.** -/
theorem leavesOut_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (c : CExpr P.R.signature), Cat.ReadoutCovered ws s k d p →
      Cat.readoutMap ws leg i s k d p j = some c → LeavesOut island Lf Core c
  | 0, _, j, c, _, h => leavesOut_occAt ws hid hocc leg hleg i j _ _ _ c h
  | d + 1, p, j, c, hc, h => by
      rw [PlusCatalogue.readoutCovered_succ] at hc
      obtain ⟨x, z, hs, hx, -, hcz⟩ := hc
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, hxz, inner, hin, rfl⟩ := h
      rw [hs] at hxz
      cases hxz
      exact LeavesOut.comp (LeavesOut.tensor (hid _) (hcup _))
        (LeavesOut.comp (LeavesOut.tensor (leavesOut_crossRight ws Pok hid hcup htab hcapP s false _
            (fun q hq => by rw [List.mem_singleton.mp hq]; exact hPflat x true hx)) (hid _))
          (LeavesOut.tensor (hid _) (LeavesOut.tensor
            (leavesOut_readoutMap i s k d z j inner hcz hin) (hid _))))

section Trees

include hid hcup hocc htab hcapP hleg hPflat

mutual
/-- **The map of a covered tree has its leaves with `Lf`.** -/
theorem leavesOut_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.TreeCovered ws s t →
      Cat.treeMap ws leg i s t j = some c → LeavesOut island Lf Core c.1
  | .equality cs, j, c, hc, h => by
      simp only [PlusCatalogue.treeMap] at h
      simp only [PlusCatalogue.TreeCovered] at hc
      exact leavesOut_forestMap i s cs j c hc h
  | .crossing _ p inv ch, j, c, hc, h => by
      simp only [PlusCatalogue.TreeCovered] at hc
      obtain ⟨hp, hch⟩ := hc
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := leavesOut_treeMap i s ch j cj hch hcj
      have hY : Pok (if inv then (Cat.flatAddr ws p, false) else (Cat.flatAddr ws p, true)) := by
        split <;> exact hPflat _ _ hp
      exact LeavesOut.comp (LeavesOut.tensor (hid _) (hcup _))
        (LeavesOut.comp (LeavesOut.tensor (leavesOut_crossRight ws Pok hid hcup htab hcapP s false _
            (fun q hq => by rw [List.mem_singleton.mp hq]; exact hY)) (hid _))
          (LeavesOut.tensor (hid _) (LeavesOut.tensor hg (hid _))))
  | .readout _ k p d, j, c, hc, h => by
      simp only [PlusCatalogue.TreeCovered] at hc
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      exact leavesOut_readoutMap ws Pok hid hcup hocc htab hcapP leg hleg hPflat i s k d p j e hc.2 he
  | .corner _, j, c, _, h => by simp [PlusCatalogue.treeMap] at h

/-- **The map of a covered forest has its leaves with `Lf`.** -/
theorem leavesOut_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.ForestCovered ws s f →
      Cat.forestMap ws leg i s f j = some c → LeavesOut island Lf Core c.1
  | .nil, j, c, _, h => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, c, hc, h => by
      simp only [PlusCatalogue.forestMap] at h
      simp only [PlusCatalogue.ForestCovered] at hc
      exact leavesOut_treeMap i s t j c hc h
  | .cons t (.cons t' rest), j, c, hc, h => by
      simp only [PlusCatalogue.ForestCovered] at hc
      obtain ⟨-, htc, hfc⟩ := hc
      simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact LeavesOut.comp (leavesOut_occAt ws hid hocc leg hleg i j _ _ _ dup hdup)
        (LeavesOut.tensor (leavesOut_forestMap i s (.cons t' rest) tj.2 rj hfc hrj)
          (leavesOut_treeMap i s t (j + 1) tj htc htj))
end

end Trees

end PlusCatalogue

end Detached

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **A property holds at the expansions of the nodes of a record from an index on**, when it holds at the expansion
of the node at every index whose earlier expansions have it. -/
theorem plusFrom_allAt (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (Q : CExpr P.R.signature → Prop)
    (r : Record) (legs : ℕ → Option (List Item × List Item))
    (hnode : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) (c : CExpr P.R.signature),
      r.exprs[i]? = some e → (∀ j c', env j = some c' → Q c') → Cat.nodePlus r.program leg K legs env i e = some c →
        Q c) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode), es = r.exprs.drop i →
      (∀ c ∈ acc, ∀ x, c = some x → Q x) → ∀ c ∈ Cat.plusFrom r.program leg K legs i acc es, ∀ x, c = some x → Q x
  | _, acc, [], _, hacc => hacc
  | i, acc, e :: rest, hes, hacc => by
      simp only [PlusCatalogue.plusFrom]
      have hi : r.exprs[i]? = some e := by
        rw [← List.head?_drop, ← hes]
        rfl
      have hrest : rest = r.exprs.drop (i + 1) := by
        rw [← List.tail_drop, ← hes]
        rfl
      refine plusFrom_allAt leg Q r legs hnode (i + 1) _ rest hrest ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine hnode _ i e x hi ?_ hx
        intro j c' hc'
        have hmem : acc.getD j none ∈ acc ∨ acc.getD j none = none := by
          rcases Nat.lt_or_ge j acc.length with hj | hj
          · left; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          · right; exact List.getD_eq_default _ _ hj
        rcases hmem with hm | hm
        · exact hacc _ hm c' hc'
        · rw [hm] at hc'; cases hc'

/-- **A property holds at the expansion `D⁺` of a record** when it holds at the identity of the empty string and at
the expansion of the node at every index whose earlier expansions have it. -/
theorem plusWithG_allAt (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (Q : CExpr P.R.signature → Prop)
    (r : Record) (hid : Q (.identity (Cat.emptyAddr r.program, false)))
    (hnode : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) (c : CExpr P.R.signature),
      r.exprs[i]? = some e → (∀ j c', env j = some c' → Q c') →
        Cat.nodePlus r.program leg K (r.exprLegs K) env i e = some c → Q c) :
    Q (Record.plusWithG Cat leg K r).2 := by
  simp only [Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => exact hid
  | some x =>
      simp only [Option.getD_some]
      have hall := plusFrom_allAt Cat K leg Q r (r.exprLegs K) hnode 0 [] r.exprs (by simp)
        (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).length
        with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **The leaves outside no island are at the word nodes**: an expression with its leaves (no composite an island)
with `Lf` has `Lf` at every word node. -/
theorem lf_wordNodes_of_leavesOut {n : ℕ} {S : CouponSignature n} {Lf Core : CExpr S → Prop} :
    ∀ (c : CExpr S), LeavesOut (fun _ => false) Lf Core c → ∀ (off o : ℕ), ∀ e ∈ wordNodesFrom c off o, Lf e.2.2
  | .comp f g, h, off, o, e, he => by
      rcases h with ⟨h, -⟩ | ⟨hf, hg⟩
      · cases h
      rcases List.mem_append.mp he with he | he
      · exact lf_wordNodes_of_leavesOut f hf _ _ e he
      · exact lf_wordNodes_of_leavesOut g hg _ _ e he
  | .tensor f g, h, off, o, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact lf_wordNodes_of_leavesOut f h.1 _ _ e he
      · exact lf_wordNodes_of_leavesOut g h.2 _ _ e he
  | .table _ _ _, h, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact h
  | .identity _, h, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact h
  | .cup _, h, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact h
  | .cap _, h, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact h
  | .occ _, _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, _, e, he => by simp [wordNodesFrom] at he

/-- **Every cap of the expansion `D⁺` of a well-typed covered record closes a port of the class `PortOK`** (the
ports below the leaves of the letters with words of old names), when the flattened words of the program have old
names and the letters of the wire types are old letters. -/
theorem capsOld_plusWith (r : Record) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hold : Cat.OldWords r.program) (hwo : Cat.WiresOld) (sel starts : ℕ → ℕ → ℕ → Bool) :
    ∀ (off o : ℕ), ∀ e ∈ wordNodesFrom (Record.plusWithG Cat (Cat.stdLegS r.program sel starts) K r).2 off o,
      ∀ q, e.2.2 = .cap q → Cat.PortOK r.program q := by
  set Lf : CExpr P.R.signature → Prop := fun s => ∀ q, s = .cap q → Cat.PortOK r.program q with hLf
  have hid : ∀ p, Lf (.identity p) := fun _ _ h => by cases h
  have hcup : ∀ p, Lf (.cup p) := fun _ _ h => by cases h
  have hread : ∀ a, Lf (.read a) := fun _ _ h => by cases h
  have hocc : ∀ k, Lf (.occ k) := fun _ _ h => by cases h
  have htab : ∀ l a b, Lf (.table l a b) := fun _ _ _ _ h => by cases h
  have hcapP : ∀ q, Cat.PortOK r.program q → Lf (.cap q) := fun q hq q' h => by cases h; exact hq
  have hflip : ∀ q, Cat.PortOK r.program q → Cat.PortOK r.program (q.1, !q.2) :=
    fun q hq => PlusCatalogue.portOK_flip hq
  have hcapW : ∀ (a : Letter) (x : Letter), x ∈ Cat.wl a →
      Lf (.cap (Cat.leafAddr r.program (x.1, false), false)) := by
    intro a x hx
    have hxl := Cat.wl_listed a x hx
    have hxf : (x.1, false) ∈ Cat.letters := by
      rcases x with ⟨n, o⟩
      cases o
      · exact hxl
      · simpa using Cat.letters_dual _ hxl
    refine hcapP _ ⟨Cat.leafAddr_lt r.program _ hxf, fun y hy => ?_⟩
    simp [portWordAt, Cat.word_leafAddr r.program _ hxf] at hy
    rw [hy]
    exact hwo a x hx
  have hPitem : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, ∀ q ∈ Cat.itemPorts r.program it,
      Cat.PortOK r.program q := fun j l hj it hit q hq =>
    PlusCatalogue.portOK_itemPorts hold hwo [it]
      (fun it' h => by rw [List.mem_singleton.mp h]; exact Record.exprLegs_inProgram K r hwt j l hj it hit) q
      (by simpa [PlusCatalogue.ports] using hq)
  have hPflat : ∀ p b, p < r.program.length → Cat.PortOK r.program (Cat.flatAddr r.program p, b) :=
    fun p b hp => PlusCatalogue.portOK_flatAddr hold p hp b
  have hleg : ∀ i j o a, LeavesOut (fun _ => false) Lf (fun _ => True) (Cat.stdLegS r.program sel starts i j o a) := by
    intro i j o a
    unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
    split_ifs
    · exact fun _ h => by cases h
    · exact hread _
    · exact hid _
  have hall : LeavesOut (fun _ => false) Lf (fun _ => True)
      (Record.plusWithG Cat (Cat.stdLegS r.program sel starts) K r).2 := by
    refine plusWithG_allAt Cat K _ (LeavesOut (fun _ => false) Lf (fun _ => True)) r (hid _) ?_
    intro env i e c hie henv hc
    have he : e ∈ r.exprs := List.mem_of_getElem? hie
    have hcovE := hcov e he
    cases e
    case fixed t s g =>
      exact PlusCatalogue.leavesOut_occAt r.program hid hocc _ hleg i 0 _ _ _ c hc
    case fixedMap t s g =>
      exact PlusCatalogue.leavesOut_occAt r.program hid hocc _ hleg i 0 _ _ _ c hc
    case detached t w =>
      obtain ⟨m, hsrc, -, -, -, htc⟩ := hcovE
      simp only [PlusCatalogue.nodePlus, hsrc] at hc
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, _, rfl⟩ := hc
      exact LeavesOut.comp (PlusCatalogue.leavesOut_occAt r.program hid hocc _ hleg i 0 _ _ _ incl hincl)
        (LeavesOut.comp (LeavesOut.tensor (hid _) (LeavesOut.tensor
            (LeavesOut.comp (PlusCatalogue.leavesOut_occAt r.program hid hocc _ hleg i 1 _ _ _ one hone)
              (PlusCatalogue.leavesOut_treeMap r.program _ hid hcup hocc htab hcapP _ hleg hPflat i _ t 2 tm
                htc htm)) (hid _)))
          (LeavesOut.comp (LeavesOut.tensor (hid _) (PlusCatalogue.leavesOut_crossLeft r.program hid htab _ _ _))
            (LeavesOut.tensor (PlusCatalogue.leavesOut_occAt r.program hid hocc _ hleg i _ _ _ _ two htwo)
              (PlusCatalogue.leavesOut_idPorts r.program hid _))))
    all_goals
      refine PlusCatalogue.leavesOut_nodePlus r.program (Cat.PortOK r.program) hid hcup hread hcapP hflip
        (fun _ _ _ _ _ _ h => by cases h) hcapW _ K (r.exprLegs K) env henv hPitem hPflat i _ hcovE ?_ ?_ ?_ c hc
      all_goals (intros; simp)
  exact lf_wordNodes_of_leavesOut _ hall

end Plus

end SymPlGH.Paper.Section14Record
