module

public import SymPlGH.Paper.Section14RecordPlusExpand
public import SymPlGH.Paper.Section14RecordPlusRunsGraph

/-!
# Every transport of `D⁺` is read at once (Section 14.10, Lemmas 14.40 and 14.47)

The expansion writes a transport of a current past a port only as `transB`, the table followed by the reader of the
transported current beside the identity of the port, `.comp (.table …) (.tensor (.read …) (.identity …))`; every other
table is a crossing of a colour letter (`crossProgram`) or a marker. The address of the source of a transport (at the
concatenation of the port with the current after it) is even, that of a crossing odd (`transAddr_even`,
`catAddr_odd`). `TransRead c` says that every table of `c` whose source is not dualized and of even address is the
first arm of such a composite; it holds for the expansion of every node (`transRead_nodePlus`) and for `D⁺` itself, with
any legs that are no tables (`Record.plusWithG_transRead`). So the first letter of the target of a transport of `D⁺` is
joined to the source letter of a reader at the next leaf (`TransRead.read_after`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **Every transport is read at once**: a table whose source is not dualized and of even address is the first arm of
a composite with a reader beside an identity. -/
def TransRead : CExpr S → Prop
  | .comp (.table _ _ _) (.tensor (.read _) (.identity _)) => True
  | .comp f g => TransRead f ∧ TransRead g
  | .tensor f g => TransRead f ∧ TransRead g
  | .table _ s _ => s.2 = true ∨ s.1 % 2 = 1
  | _ => True

theorem transRead_comp {f g : CExpr S} (hf : TransRead f) (hg : TransRead g) : TransRead (.comp f g) := by
  cases f with
  | table l s t =>
      cases g with
      | tensor a b =>
          cases a with
          | read x => cases b <;> simp_all [TransRead]
          | _ => simp_all [TransRead]
      | _ => simp_all [TransRead]
  | _ => simp_all [TransRead]

theorem transRead_tensor {f g : CExpr S} (hf : TransRead f) (hg : TransRead g) : TransRead (.tensor f g) := ⟨hf, hg⟩

theorem transRead_pat (l : ℕ) (s t : ℕ × Bool) (a : Fin n) (w : ℕ × Bool) :
    TransRead (S := S) (.comp (.table l s t) (.tensor (.read a) (.identity w))) := trivial

/-- **The first letter of the target of a transport is joined to the source letter of the reader after it.** -/
theorem TransRead.read_after (ws : WordProgram) : ∀ {c : CExpr S} (o : ℕ), TransRead c →
    ∀ {o' l : ℕ} {s t : ℕ × Bool}, (o', CExpr.table l s t) ∈ leavesFrom c o → s.2 = false → s.1 % 2 = 0 →
      0 < (portWordAt ws t).length →
      (∃ a, (o' + 1, CExpr.read a) ∈ leavesFrom c o) ∧
        RunJoins ws c o (o', (portWordAt ws s).length) (o' + 1, 0) false
  | .comp f g, o, hc, o', l, s, t, hm, hs2, hse, ht => by
      by_cases hpat : ∃ l₀ s₀ t₀ a w, f = .table l₀ s₀ t₀ ∧ g = .tensor (.read a) (.identity w)
      · obtain ⟨l₀, s₀, t₀, a, w, rfl, rfl⟩ := hpat
        simp only [leavesFrom, leafCount, List.mem_append, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · refine ⟨⟨a, by simp [leavesFrom, leafCount]⟩, Or.inr (Or.inr ⟨0, false, false, ?_, ?_, rfl⟩)⟩
          · simp only [runTgt, List.getElem?_map, List.getElem?_range ht, Option.map_some, Nat.add_zero]
          · simp [runSrc, leafCount, lettersAt]
        · cases h
        · cases h
      · have hc' : TransRead f ∧ TransRead g := by
          cases f with
          | table l₀ s₀ t₀ =>
              cases g with
              | tensor a b =>
                  cases a with
                  | read x =>
                      cases b with
                      | identity w => exact absurd ⟨l₀, s₀, t₀, x, w, rfl, rfl⟩ hpat
                      | _ => exact hc
                  | _ => exact hc
              | _ => exact hc
          | _ => exact hc
        simp only [leavesFrom, List.mem_append] at hm
        rcases hm with hm | hm
        · obtain ⟨h1, h2⟩ := TransRead.read_after ws o hc'.1 hm hs2 hse ht
          obtain ⟨a, ha⟩ := h1
          exact ⟨⟨a, List.mem_append_left _ ha⟩, Or.inl h2⟩
        · obtain ⟨h1, h2⟩ := TransRead.read_after ws _ hc'.2 hm hs2 hse ht
          obtain ⟨a, ha⟩ := h1
          exact ⟨⟨a, List.mem_append_right _ ha⟩, Or.inr (Or.inl h2)⟩
  | .tensor f g, o, hc, o', l, s, t, hm, hs2, hse, ht => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨⟨a, ha⟩, h2⟩ := TransRead.read_after ws o hc.1 hm hs2 hse ht
        exact ⟨⟨a, List.mem_append_left _ ha⟩, Or.inl h2⟩
      · obtain ⟨⟨a, ha⟩, h2⟩ := TransRead.read_after ws _ hc.2 hm hs2 hse ht
        exact ⟨⟨a, List.mem_append_right _ ha⟩, Or.inr h2⟩
  | .table l₀ s₀ t₀, o, hc, o', l, s, t, hm, hs2, hse, _ => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hm
      obtain ⟨-, -, rfl, -⟩ := hm
      simp only [TransRead] at hc
      rcases hc with h | h
      · rw [h] at hs2; cases hs2
      · omega
  | .occ _, _, _, _, _, _, _, hm, _, _, _ | .read _, _, _, _, _, _, _, hm, _, _, _
  | .identity _, _, _, _, _, _, _, hm, _, _, _ | .cup _, _, _, _, _, _, _, hm, _, _, _
  | .cap _, _, _, _, _, _, _, hm, _, _, _ | .select _, _, _, _, _, _, _, hm, _, _, _ => by
      simp [leavesFrom] at hm

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

namespace PlusCatalogue

theorem catAddr_odd (q : ℕ) (b s c : Bool) : (Cat.catAddr ws q b s c true) % 2 = 1 := by
  unfold catAddr; simp only [Bool.toNat_true]; omega

theorem transAddr_even (q : ℕ) (b : Bool) (a : Letter) : (Cat.transAddr ws q b a true) % 2 = 0 := by
  unfold transAddr
  simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero]
  rw [show 18 * Cat.n1 ws + 4 * Cat.letters.length * q + 2 * Cat.letters.length * b.toNat + 2 * Cat.letters.idxOf a =
    2 * (9 * Cat.n1 ws + 2 * Cat.letters.length * q + Cat.letters.length * b.toNat + Cat.letters.idxOf a) by ring]
  exact Nat.mul_mod_right 2 _

variable {Cat}

theorem transRead_idPorts : ∀ ps : List (ℕ × Bool), TransRead (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => transRead_tensor trivial (transRead_idPorts (q :: ps))

theorem transRead_cupPorts : ∀ ps : List (ℕ × Bool), TransRead (Cat.cupPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => transRead_comp trivial (transRead_tensor trivial (transRead_tensor (transRead_cupPorts (q :: ps))
      trivial))

theorem transRead_capPorts : ∀ ps : List (ℕ × Bool), TransRead (Cat.capPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => transRead_comp (transRead_tensor (transRead_idPorts ws _)
      (transRead_tensor trivial (transRead_idPorts ws _))) (transRead_capPorts (q :: ps))

theorem transRead_crossP (s c : Bool) (p : ℕ × Bool) : TransRead (Cat.crossProgram ws s c p) :=
  Or.inr (catAddr_odd Cat ws _ _ _ _)

theorem transRead_crossPinv (s c : Bool) (p : ℕ × Bool) : TransRead (Cat.crossPinv ws s c p) :=
  transRead_comp (transRead_tensor trivial (transRead_tensor trivial trivial))
    (transRead_comp (transRead_tensor trivial (transRead_tensor (transRead_crossP ws s c _) trivial))
      (transRead_tensor trivial (transRead_tensor trivial trivial)))

theorem transRead_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool), TransRead (Cat.crossLeftRev ws s c ps)
  | [] => trivial
  | q :: rest => transRead_comp (transRead_tensor (transRead_idPorts ws _) (transRead_crossP ws s c q))
      (transRead_tensor (transRead_crossLeftRev s c rest) trivial)

theorem transRead_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : TransRead (Cat.crossLeft ws s c ps) :=
  transRead_crossLeftRev ws s c _

theorem transRead_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool), TransRead (Cat.crossRight ws s c ps)
  | [] => trivial
  | p :: ps => transRead_comp (transRead_tensor (transRead_crossPinv ws s c p) (transRead_idPorts ws _))
      (transRead_tensor trivial (transRead_crossRight s c ps))

theorem transRead_transB (a : ℕ × Bool) (M : ℕ) : TransRead (Cat.transB ws a M) := trivial

theorem transRead_transF : ∀ (D : List (ℕ × Bool)) (M : ℕ), TransRead (Cat.transF ws D M)
  | [], _ => trivial
  | [a], M => transRead_transB ws a M
  | a :: b :: L, M => transRead_comp (transRead_tensor trivial (transRead_transF (b :: L) M))
      (transRead_tensor (transRead_transB ws _ _) (transRead_idPorts ws _))

theorem transRead_sideE (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    {x : CExpr P.R.signature} (hx : TransRead x) : TransRead (Cat.sideE ws D ok wires tgtWires x) := by
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · exact transRead_idPorts ws _
  · split
    · split_ifs
      · exact transRead_comp (transRead_tensor trivial (transRead_tensor (transRead_idPorts ws _) trivial))
          (transRead_comp (transRead_tensor trivial (transRead_tensor (transRead_transF ws _ _) trivial))
            (transRead_tensor trivial (transRead_tensor (transRead_idPorts ws _) trivial)))
      · exact hx
    · split_ifs
      · exact transRead_comp (transRead_tensor (transRead_cupPorts ws _) (transRead_tensor trivial
          (transRead_idPorts ws _))) (transRead_comp (transRead_tensor (transRead_idPorts ws _)
            (transRead_tensor (transRead_transF ws _ _) (transRead_idPorts ws _)))
            (transRead_tensor (transRead_idPorts ws _) (transRead_tensor trivial (transRead_capPorts ws _))))
      · exact hx
    · exact hx
  · exact hx

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, TransRead (leg i j o a))
include hleg

theorem transRead_readsAt (i j : ℕ) : ∀ (offset : ℕ) (w : Word), TransRead (Cat.readsAt ws (leg i j) offset w)
  | _, [] => trivial
  | offset, a :: rest => transRead_tensor (hleg i j offset a) (transRead_readsAt i j (offset + 1) rest)

theorem transRead_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occAt ws leg i j k u v = some c → TransRead c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact transRead_comp (transRead_readsAt ws leg hleg i j _ _)
        (transRead_comp trivial (transRead_readsAt ws leg hleg i j _ _))

theorem transRead_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws leg i s k d p j = some c → TransRead c
  | 0, _, j, c, h => transRead_occAt ws leg hleg i j _ _ _ c h
  | d + 1, p, j, c, h => by
      simp only [readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, _, inner, hin, rfl⟩ := h
      exact transRead_comp (transRead_tensor trivial trivial)
        (transRead_comp (transRead_tensor (transRead_crossRight ws _ _ _) trivial)
          (transRead_tensor trivial (transRead_tensor (transRead_readoutMap i s k d _ j inner hin) trivial)))

mutual
theorem transRead_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.treeMap ws leg i s t j = some c → TransRead c.1
  | .equality cs, j, c, h => by
      simp only [treeMap] at h
      exact transRead_forestMap i s cs j c h
  | .crossing _ p inv ch, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := transRead_treeMap i s ch j cj hcj
      exact transRead_comp (transRead_tensor trivial trivial)
        (transRead_comp (transRead_tensor (transRead_crossRight ws _ _ _) trivial)
          (transRead_tensor trivial (transRead_tensor hg trivial)))
  | .readout _ k p d, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      exact transRead_readoutMap ws leg hleg i s k d p j e he
  | .corner _, j, c, h => by simp [treeMap] at h

theorem transRead_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.forestMap ws leg i s f j = some c → TransRead c.1
  | .nil, j, c, h => by simp [forestMap] at h
  | .cons t .nil, j, c, h => by
      simp only [forestMap] at h
      exact transRead_treeMap i s t j c h
  | .cons t (.cons t' rest), j, c, h => by
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact transRead_comp (transRead_occAt ws leg hleg i j _ _ _ dup hdup)
        (transRead_tensor (transRead_forestMap i s (.cons t' rest) tj.2 rj hrj) (transRead_treeMap i s t (j + 1) tj htj))
end

variable (K : RecordKit)

/-- **The expansion of a node reads every transport at once.** -/
theorem transRead_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → TransRead c) (i : ℕ) :
    ∀ (e : ENode) (c : CExpr P.R.signature), Cat.nodePlus ws leg K legs env i e = some c → TransRead c := by
  intro e c h
  cases e with
  | fixed t s g => exact transRead_occAt ws leg hleg i 0 _ _ _ c h
  | fixedMap t s g => exact transRead_occAt ws leg hleg i 0 _ _ _ c h
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; trivial
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; trivial
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, _, lL, _, lJ, _, cJ, _, cR, _, cL, _, cLt, _, cRt, _, rfl⟩ := h
      exact transRead_comp (transRead_tensor (transRead_idPorts ws _) (transRead_cupPorts ws _))
        (transRead_comp (transRead_tensor (transRead_comp (transRead_tensor (transRead_idPorts ws _)
          (transRead_sideE ws _ _ _ _ (henv _ _ hxL))) (transRead_tensor (transRead_sideE ws _ _ _ _ (henv _ _ hxR))
            (transRead_idPorts ws _))) (transRead_idPorts ws _))
          (transRead_comp (transRead_tensor (transRead_idPorts ws _) (transRead_tensor (henv _ _ hxJ)
            (transRead_idPorts ws _))) (transRead_tensor (transRead_capPorts ws _) (transRead_idPorts ws _))))
  | juxt a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact transRead_tensor (henv _ _ hx) (henv _ _ hy)
  | mtensor a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact transRead_tensor (henv _ _ hx) (henv _ _ hy)
  | apply m a =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact transRead_comp (henv _ _ hx) (henv _ _ hy)
  | mcomp a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact transRead_comp (henv _ _ hx) (henv _ _ hy)
  | scalar _ a =>
      simp only [nodePlus] at h
      exact henv _ _ h
  | placeCup p a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact transRead_comp (henv _ _ hx) (transRead_tensor (transRead_idPorts ws _)
        (transRead_tensor trivial (transRead_idPorts ws _)))
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact transRead_comp (transRead_cupPorts ws _) (transRead_comp (transRead_tensor (transRead_idPorts ws _)
        (transRead_tensor (henv _ _ hx) (transRead_idPorts ws _))) (transRead_tensor (transRead_capPorts ws _)
          (transRead_idPorts ws _)))
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, dd, _, rfl⟩ := h
      exact transRead_comp (henv _ _ hx) (transRead_tensor (transRead_idPorts ws _)
        (transRead_tensor trivial (transRead_idPorts ws _)))
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact transRead_comp (transRead_tensor (transRead_cupPorts ws _) (transRead_idPorts ws _))
        (transRead_tensor (transRead_idPorts ws _) (henv _ _ hx))
  | transport p w inv =>
      simp only [nodePlus] at h
      split at h
      · split at h
        · split at h
          · cases h
            exact transRead_comp (transRead_tensor trivial (transRead_tensor trivial trivial))
              (transRead_comp (transRead_tensor trivial (transRead_tensor trivial trivial))
                (transRead_tensor trivial (transRead_tensor trivial trivial)))
          · cases h; trivial
        · cases h
      · split at h
        · cases h
          exact transRead_comp (transRead_tensor trivial (transRead_tensor trivial trivial))
            (transRead_comp (transRead_tensor trivial (transRead_tensor trivial trivial))
              (transRead_tensor trivial (transRead_tensor trivial trivial)))
        · cases h
      · cases h
  | detached t w =>
      simp only [nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, _, rfl⟩ := h
        exact transRead_comp (transRead_occAt ws leg hleg i 0 _ _ _ incl hincl)
          (transRead_comp (transRead_tensor trivial (transRead_tensor (transRead_comp
            (transRead_occAt ws leg hleg i 1 _ _ _ one hone) (transRead_treeMap ws leg hleg i _ t 2 tm htm)) trivial))
            (transRead_comp (transRead_tensor trivial (transRead_crossLeft ws _ _ _))
              (transRead_tensor (transRead_occAt ws leg hleg i _ _ _ _ two htwo) (transRead_idPorts ws _))))
      · cases h

theorem transRead_plusFrom (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ c ∈ acc, ∀ x, c = some x → TransRead x) →
        ∀ c ∈ Cat.plusFrom ws leg K legs i acc es, ∀ x, c = some x → TransRead x
  | _, acc, [], hacc => hacc
  | i, acc, e :: rest, hacc => by
      simp only [plusFrom]
      refine transRead_plusFrom legs (i + 1) _ rest ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine transRead_nodePlus ws leg hleg K legs _ ?_ i e x hx
        intro j c' hc'
        have hmem : acc.getD j none ∈ acc ∨ acc.getD j none = none := by
          rcases Nat.lt_or_ge j acc.length with hj | hj
          · left; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          · right; exact List.getD_eq_default _ _ hj
        rcases hmem with hm | hm
        · exact hacc _ hm c' hc'
        · rw [hm] at hc'; cases hc'

end PlusCatalogue

/-- **The expansion reads every transport at once**, for legs that are no tables of even address. -/
theorem Record.plusWithG_transRead (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hleg : ∀ i j o a, TransRead (leg i j o a)) (K : RecordKit) (r : Record) :
    TransRead (Record.plusWithG Cat leg K r).2 := by
  simp only [Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => trivial
  | some x =>
      simp only [Option.getD_some]
      have hall := PlusCatalogue.transRead_plusFrom (Cat := Cat) r.program leg hleg K (r.exprLegs K) 0 [] r.exprs
        (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).length
        with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **`D⁺` reads every transport at once.** -/
theorem Record.plusWith_transRead (Cat : PlusCatalogue P) (sel starts : ℕ → ℕ → ℕ → Bool) (K : RecordKit)
    (r : Record) : TransRead (Record.plusWithG Cat (Cat.stdLegS r.program sel starts) K r).2 := by
  refine Record.plusWithG_transRead Cat _ (fun i j o a => ?_) K r
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split
  · trivial
  · split <;> trivial

end SymPlGH.Paper.Section14Record
