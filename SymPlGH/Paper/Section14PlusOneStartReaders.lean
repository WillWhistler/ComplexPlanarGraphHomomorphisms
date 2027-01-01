module

public import SymPlGH.Paper.Section14RecordPlusRunsTransRead
public import SymPlGH.Paper.Section14RecordPlusRuns

/-!
# Every reader of the expansion with markers reads a transport (Lemma 14.36)

Beside its legs, the expansion writes a reader only in `transB`, the table of a transport followed by the reader of
the transported current beside the identity of the port, `.comp (.table …) (.tensor (.read …) (.identity …))`, whose
table has a source that is not dualized, of even address (`transAddr_even`). `ReadTrans c` says that every reader of
`c` is the reader of such a composite; it holds for the expansion of every node (`readTrans_nodePlus`) and for the
expansion with markers (`Record.plusTagged_readTrans`). So the source letter of a reader of the expansion with markers
is joined to the first letter of the target of a transport at the leaf before it (`ReadTrans.read_before`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **Every reader reads a transport**: a reader of the expression is the reader of a composite of a table, whose
source is not dualized and of even address, with a reader beside an identity. -/
def ReadTrans : CExpr S → Prop
  | .comp (.table _ s _) (.tensor (.read _) (.identity _)) => s.2 = false ∧ s.1 % 2 = 0
  | .comp f g => ReadTrans f ∧ ReadTrans g
  | .tensor f g => ReadTrans f ∧ ReadTrans g
  | .read _ => False
  | _ => True

theorem readTrans_comp {f g : CExpr S} (hf : ReadTrans f) (hg : ReadTrans g) : ReadTrans (.comp f g) := by
  cases f with
  | table l s t =>
      cases g with
      | tensor a b =>
          cases a with
          | read x => cases b <;> simp_all [ReadTrans]
          | _ => simp_all [ReadTrans]
      | _ => simp_all [ReadTrans]
  | _ => simp_all [ReadTrans]

theorem readTrans_tensor {f g : CExpr S} (hf : ReadTrans f) (hg : ReadTrans g) : ReadTrans (.tensor f g) := ⟨hf, hg⟩

theorem readTrans_pat (l : ℕ) (s t : ℕ × Bool) (a : Fin n) (w : ℕ × Bool) (hs : s.2 = false)
    (he : s.1 % 2 = 0) : ReadTrans (S := S) (.comp (.table l s t) (.tensor (.read a) (.identity w))) := ⟨hs, he⟩

/-- **The source letter of a reader is joined to the first letter of the target of a transport** at the leaf before
it. -/
theorem ReadTrans.read_before (ws : WordProgram) : ∀ {c : CExpr S} (o : ℕ), ReadTrans c →
    ∀ {o' : ℕ} {a : Fin n}, (o', CExpr.read a) ∈ leavesFrom c o →
      ∃ ot l s t, o' = ot + 1 ∧ (ot, CExpr.table l s t) ∈ leavesFrom c o ∧ s.2 = false ∧ s.1 % 2 = 0 ∧
        (0 < (portWordAt ws t).length → RunJoins ws c o (ot, (portWordAt ws s).length) (o', 0) false)
  | .comp f g, o, hc, o', a', hm => by
      by_cases hpat : ∃ l₀ s₀ t₀ a w, f = .table l₀ s₀ t₀ ∧ g = .tensor (.read a) (.identity w)
      · obtain ⟨l₀, s₀, t₀, a, w, rfl, rfl⟩ := hpat
        simp only [leavesFrom, leafCount, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
        · cases h
        · refine ⟨o, l₀, s₀, t₀, rfl, by simp [leavesFrom], hc.1, hc.2, fun ht =>
            Or.inr (Or.inr ⟨0, false, false, ?_, ?_, rfl⟩)⟩
          · simp only [runTgt, List.getElem?_map, List.getElem?_range ht, Option.map_some, Nat.add_zero]
          · simp [runSrc, leafCount, lettersAt]
        · cases h
      · have hc' : ReadTrans f ∧ ReadTrans g := by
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
        · obtain ⟨ot, l, s, t, h1, h2, h3, h4, h5⟩ := ReadTrans.read_before ws o hc'.1 hm
          exact ⟨ot, l, s, t, h1, List.mem_append_left _ h2, h3, h4, fun ht => Or.inl (h5 ht)⟩
        · obtain ⟨ot, l, s, t, h1, h2, h3, h4, h5⟩ := ReadTrans.read_before ws _ hc'.2 hm
          exact ⟨ot, l, s, t, h1, List.mem_append_right _ h2, h3, h4, fun ht => Or.inr (Or.inl (h5 ht))⟩
  | .tensor f g, o, hc, o', a', hm => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨ot, l, s, t, h1, h2, h3, h4, h5⟩ := ReadTrans.read_before ws o hc.1 hm
        exact ⟨ot, l, s, t, h1, List.mem_append_left _ h2, h3, h4, fun ht => Or.inl (h5 ht)⟩
      · obtain ⟨ot, l, s, t, h1, h2, h3, h4, h5⟩ := ReadTrans.read_before ws _ hc.2 hm
        exact ⟨ot, l, s, t, h1, List.mem_append_right _ h2, h3, h4, fun ht => Or.inr (h5 ht)⟩
  | .read _, o, hc, _, _, _ => hc.elim
  | .occ _, _, _, _, _, hm | .table _ _ _, _, _, _, _, hm
  | .identity _, _, _, _, _, hm | .cup _, _, _, _, _, hm
  | .cap _, _, _, _, _, hm | .select _, _, _, _, _, hm => by
      simp [leavesFrom] at hm

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

namespace PlusCatalogue

variable {Cat}

theorem readTrans_idPorts : ∀ ps : List (ℕ × Bool), ReadTrans (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => readTrans_tensor trivial (readTrans_idPorts (q :: ps))

theorem readTrans_cupPorts : ∀ ps : List (ℕ × Bool), ReadTrans (Cat.cupPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => readTrans_comp trivial (readTrans_tensor trivial (readTrans_tensor (readTrans_cupPorts (q :: ps))
      trivial))

theorem readTrans_capPorts : ∀ ps : List (ℕ × Bool), ReadTrans (Cat.capPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => readTrans_comp (readTrans_tensor (readTrans_idPorts ws _)
      (readTrans_tensor trivial (readTrans_idPorts ws _))) (readTrans_capPorts (q :: ps))

theorem readTrans_crossP (s c : Bool) (p : ℕ × Bool) : ReadTrans (Cat.crossProgram ws s c p) := trivial

theorem readTrans_crossPinv (s c : Bool) (p : ℕ × Bool) : ReadTrans (Cat.crossPinv ws s c p) :=
  readTrans_comp (readTrans_tensor trivial (readTrans_tensor trivial trivial))
    (readTrans_comp (readTrans_tensor trivial (readTrans_tensor (readTrans_crossP ws s c _) trivial))
      (readTrans_tensor trivial (readTrans_tensor trivial trivial)))

theorem readTrans_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool), ReadTrans (Cat.crossLeftRev ws s c ps)
  | [] => trivial
  | q :: rest => readTrans_comp (readTrans_tensor (readTrans_idPorts ws _) (readTrans_crossP ws s c q))
      (readTrans_tensor (readTrans_crossLeftRev s c rest) trivial)

theorem readTrans_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : ReadTrans (Cat.crossLeft ws s c ps) :=
  readTrans_crossLeftRev ws s c _

theorem readTrans_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool), ReadTrans (Cat.crossRight ws s c ps)
  | [] => trivial
  | p :: ps => readTrans_comp (readTrans_tensor (readTrans_crossPinv ws s c p) (readTrans_idPorts ws _))
      (readTrans_tensor trivial (readTrans_crossRight s c ps))

theorem readTrans_transB (a : ℕ × Bool) (M : ℕ) : ReadTrans (Cat.transB ws a M) :=
  ⟨rfl, PlusCatalogue.transAddr_even Cat ws _ _ _⟩

theorem readTrans_transF : ∀ (D : List (ℕ × Bool)) (M : ℕ), ReadTrans (Cat.transF ws D M)
  | [], _ => trivial
  | [a], M => readTrans_transB ws a M
  | a :: b :: L, M => readTrans_comp (readTrans_tensor trivial (readTrans_transF (b :: L) M))
      (readTrans_tensor (readTrans_transB ws _ _) (readTrans_idPorts ws _))

theorem readTrans_sideE (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    {x : CExpr P.R.signature} (hx : ReadTrans x) : ReadTrans (Cat.sideE ws D ok wires tgtWires x) := by
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · exact readTrans_idPorts ws _
  · split
    · split_ifs
      · exact readTrans_comp (readTrans_tensor trivial (readTrans_tensor (readTrans_idPorts ws _) trivial))
          (readTrans_comp (readTrans_tensor trivial (readTrans_tensor (readTrans_transF ws _ _) trivial))
            (readTrans_tensor trivial (readTrans_tensor (readTrans_idPorts ws _) trivial)))
      · exact hx
    · split_ifs
      · exact readTrans_comp (readTrans_tensor (readTrans_cupPorts ws _) (readTrans_tensor trivial
          (readTrans_idPorts ws _))) (readTrans_comp (readTrans_tensor (readTrans_idPorts ws _)
            (readTrans_tensor (readTrans_transF ws _ _) (readTrans_idPorts ws _)))
            (readTrans_tensor (readTrans_idPorts ws _) (readTrans_tensor trivial (readTrans_capPorts ws _))))
      · exact hx
    · exact hx
  · exact hx

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, ReadTrans (leg i j o a))
include hleg

theorem readTrans_readsAt (i j : ℕ) : ∀ (offset : ℕ) (w : Word), ReadTrans (Cat.readsAt ws (leg i j) offset w)
  | _, [] => trivial
  | offset, a :: rest => readTrans_tensor (hleg i j offset a) (readTrans_readsAt i j (offset + 1) rest)

theorem readTrans_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occAt ws leg i j k u v = some c → ReadTrans c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact readTrans_comp (readTrans_readsAt ws leg hleg i j _ _)
        (readTrans_comp trivial (readTrans_readsAt ws leg hleg i j _ _))

theorem readTrans_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws leg i s k d p j = some c → ReadTrans c
  | 0, _, j, c, h => readTrans_occAt ws leg hleg i j _ _ _ c h
  | d + 1, p, j, c, h => by
      simp only [readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, _, inner, hin, rfl⟩ := h
      exact readTrans_comp (readTrans_tensor trivial trivial)
        (readTrans_comp (readTrans_tensor (readTrans_crossRight ws _ _ _) trivial)
          (readTrans_tensor trivial (readTrans_tensor (readTrans_readoutMap i s k d _ j inner hin) trivial)))

mutual
theorem readTrans_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.treeMap ws leg i s t j = some c → ReadTrans c.1
  | .equality cs, j, c, h => by
      simp only [treeMap] at h
      exact readTrans_forestMap i s cs j c h
  | .crossing _ p inv ch, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := readTrans_treeMap i s ch j cj hcj
      exact readTrans_comp (readTrans_tensor trivial trivial)
        (readTrans_comp (readTrans_tensor (readTrans_crossRight ws _ _ _) trivial)
          (readTrans_tensor trivial (readTrans_tensor hg trivial)))
  | .readout _ k p d, j, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      exact readTrans_readoutMap ws leg hleg i s k d p j e he
  | .corner _, j, c, h => by simp [treeMap] at h

theorem readTrans_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.forestMap ws leg i s f j = some c → ReadTrans c.1
  | .nil, j, c, h => by simp [forestMap] at h
  | .cons t .nil, j, c, h => by
      simp only [forestMap] at h
      exact readTrans_treeMap i s t j c h
  | .cons t (.cons t' rest), j, c, h => by
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact readTrans_comp (readTrans_occAt ws leg hleg i j _ _ _ dup hdup)
        (readTrans_tensor (readTrans_forestMap i s (.cons t' rest) tj.2 rj hrj) (readTrans_treeMap i s t (j + 1) tj htj))
end

variable (K : RecordKit)

/-- **The expansion of a node reads every transport at once.** -/
theorem readTrans_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → ReadTrans c) (i : ℕ) :
    ∀ (e : ENode) (c : CExpr P.R.signature), Cat.nodePlus ws leg K legs env i e = some c → ReadTrans c := by
  intro e c h
  cases e with
  | fixed t s g => exact readTrans_occAt ws leg hleg i 0 _ _ _ c h
  | fixedMap t s g => exact readTrans_occAt ws leg hleg i 0 _ _ _ c h
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; trivial
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; trivial
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, _, lL, _, lJ, _, cJ, _, cR, _, cL, _, cLt, _, cRt, _, rfl⟩ := h
      exact readTrans_comp (readTrans_tensor (readTrans_idPorts ws _) (readTrans_cupPorts ws _))
        (readTrans_comp (readTrans_tensor (readTrans_comp (readTrans_tensor (readTrans_idPorts ws _)
          (readTrans_sideE ws _ _ _ _ (henv _ _ hxL))) (readTrans_tensor (readTrans_sideE ws _ _ _ _ (henv _ _ hxR))
            (readTrans_idPorts ws _))) (readTrans_idPorts ws _))
          (readTrans_comp (readTrans_tensor (readTrans_idPorts ws _) (readTrans_tensor (henv _ _ hxJ)
            (readTrans_idPorts ws _))) (readTrans_tensor (readTrans_capPorts ws _) (readTrans_idPorts ws _))))
  | juxt a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact readTrans_tensor (henv _ _ hx) (henv _ _ hy)
  | mtensor a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact readTrans_tensor (henv _ _ hx) (henv _ _ hy)
  | apply m a =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact readTrans_comp (henv _ _ hx) (henv _ _ hy)
  | mcomp a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact readTrans_comp (henv _ _ hx) (henv _ _ hy)
  | scalar _ a =>
      simp only [nodePlus] at h
      exact henv _ _ h
  | placeCup p a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact readTrans_comp (henv _ _ hx) (readTrans_tensor (readTrans_idPorts ws _)
        (readTrans_tensor trivial (readTrans_idPorts ws _)))
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact readTrans_comp (readTrans_cupPorts ws _) (readTrans_comp (readTrans_tensor (readTrans_idPorts ws _)
        (readTrans_tensor (henv _ _ hx) (readTrans_idPorts ws _))) (readTrans_tensor (readTrans_capPorts ws _)
          (readTrans_idPorts ws _)))
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, dd, _, rfl⟩ := h
      exact readTrans_comp (henv _ _ hx) (readTrans_tensor (readTrans_idPorts ws _)
        (readTrans_tensor trivial (readTrans_idPorts ws _)))
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact readTrans_comp (readTrans_tensor (readTrans_cupPorts ws _) (readTrans_idPorts ws _))
        (readTrans_tensor (readTrans_idPorts ws _) (henv _ _ hx))
  | transport p w inv =>
      simp only [nodePlus] at h
      split at h
      · split at h
        · split at h
          · cases h
            exact readTrans_comp (readTrans_tensor trivial (readTrans_tensor trivial trivial))
              (readTrans_comp (readTrans_tensor trivial (readTrans_tensor ⟨rfl, PlusCatalogue.transAddr_even Cat ws _ _ _⟩ trivial))
                (readTrans_tensor trivial (readTrans_tensor trivial trivial)))
          · cases h; exact ⟨rfl, PlusCatalogue.transAddr_even Cat ws _ _ _⟩
        · cases h
      · split at h
        · cases h
          exact readTrans_comp (readTrans_tensor trivial (readTrans_tensor trivial trivial))
            (readTrans_comp (readTrans_tensor trivial (readTrans_tensor ⟨rfl, PlusCatalogue.transAddr_even Cat ws _ _ _⟩ trivial))
              (readTrans_tensor trivial (readTrans_tensor trivial trivial)))
        · cases h
      · cases h
  | detached t w =>
      simp only [nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, _, rfl⟩ := h
        exact readTrans_comp (readTrans_occAt ws leg hleg i 0 _ _ _ incl hincl)
          (readTrans_comp (readTrans_tensor trivial (readTrans_tensor (readTrans_comp
            (readTrans_occAt ws leg hleg i 1 _ _ _ one hone) (readTrans_treeMap ws leg hleg i _ t 2 tm htm)) trivial))
            (readTrans_comp (readTrans_tensor trivial (readTrans_crossLeft ws _ _ _))
              (readTrans_tensor (readTrans_occAt ws leg hleg i _ _ _ _ two htwo) (readTrans_idPorts ws _))))
      · cases h

theorem readTrans_plusFrom (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ c ∈ acc, ∀ x, c = some x → ReadTrans x) →
        ∀ c ∈ Cat.plusFrom ws leg K legs i acc es, ∀ x, c = some x → ReadTrans x
  | _, acc, [], hacc => hacc
  | i, acc, e :: rest, hacc => by
      simp only [plusFrom]
      refine readTrans_plusFrom legs (i + 1) _ rest ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine readTrans_nodePlus ws leg hleg K legs _ ?_ i e x hx
        intro j c' hc'
        have hmem : acc.getD j none ∈ acc ∨ acc.getD j none = none := by
          rcases Nat.lt_or_ge j acc.length with hj | hj
          · left; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          · right; exact List.getD_eq_default _ _ hj
        rcases hmem with hm | hm
        · exact hacc _ hm c' hc'
        · rw [hm] at hc'; cases hc'

end PlusCatalogue

/-- **Every reader of the expansion reads a transport**, for legs that are no readers. -/
theorem Record.plusWithG_readTrans (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hleg : ∀ i j o a, ReadTrans (leg i j o a)) (K : RecordKit) (r : Record) :
    ReadTrans (Record.plusWithG Cat leg K r).2 := by
  simp only [Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => trivial
  | some x =>
      simp only [Option.getD_some]
      have hall := PlusCatalogue.readTrans_plusFrom (Cat := Cat) r.program leg hleg K (r.exprLegs K) 0 [] r.exprs
        (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).length
        with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **Every reader of the expansion with markers reads a transport.** -/
theorem Record.plusTagged_readTrans (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) :
    ReadTrans (Record.plusTagged Cat K r).2 :=
  Record.plusWithG_readTrans Cat _ (fun _ _ _ _ => by unfold PlusCatalogue.legTag; trivial) K r

end SymPlGH.Paper.Section14Record
