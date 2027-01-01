module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryFamilies

/-!
# Every wrap and every bend of the discs of `D⁺` has an entry (Lemma 14.36)

The entries of `Record.wrapEs` cover the family of the disc of every node of the expressions, and the family of its
construction (C1) (`Record.wrapEs_cover`): every wrap and every bend of the family has an entry at its position with
its string. In particular every wrap of the pruned family of the disc of the root has an entry
(`Record.wrapEs_root_cover`).

* `famCovered_crossWraps`, `detRead_cover`, `detTree_cover`, `detForest_cover`: the discs of a detached tree;
* `Record.wrapEs_cover`: **the entries cover the families of the node `i`**, by induction on `i`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-! ## The discs of a detached tree -/

/-- **The wraps by the blocks of a cut string round a disc** are covered by their entries and those of the disc inside. -/
theorem famCovered_crossWraps (s : Bool) (o i : ℕ) (b : Bool) (cuts : List ℕ) {D : Disc Letter (Piece P)}
    {es : List GeomEntry} (h : FamCovered D.family es) :
    FamCovered (crossWraps Cat r.program s (refsCut Cat r.program (i + 1) i b cuts) D).family
      (crossWrapsE Cat r o i b cuts ++ prefE (p36WrapSteps (refsCut Cat r.program (i + 1) i b cuts).length) es) := by
  intro e he S hS
  unfold crossWraps crossWrap at he
  rcases family_wrapChain _ (fun q => Cat.pws r.program [(Cat.flatAddr r.program q.1, q.2)]) _ (0, false) _ _ e he
      S hS with ⟨t, ht, h3, h4⟩ | ⟨e', he', h3, h4⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, by rw [h3, h4]⟩)⟩
  · obtain ⟨k, hk⟩ := h e' he' S h4
    exact ⟨k, List.mem_append_right _ (List.mem_map.mpr ⟨_, hk, by rw [h3]⟩)⟩

theorem detRead_cover (i : ℕ) (s : Bool) (k : ℕ) : ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)),
    detRead Cat r.program leg i s k d p j G = some D → ∀ o, FamCovered D.family (Record.detReadE Cat K r k d p o G)
  | 0, p, j, G, D, hD, o => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨x, _, rfl⟩ := hD
      intro e he S hS
      simp only [readDisc0, Disc.family, Body.family, List.map_nil, List.mem_cons, List.mem_map,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | ⟨e', h', rfl⟩ <;> simp_all [Disc.str]
  | d + 1, p, j, G, D, hD, o => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, hxz, D', hD', rfl⟩ := hD
      simp only [Record.detReadE, hxz]
      exact famCovered_crossWraps Cat r s _ _ _ _ (detRead_cover i s k d _ _ _ D' hD' _)

mutual
theorem detTree_cover (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ) (G : List ℕ) (dc : Disc Letter (Piece P) × ℕ),
    detTree Cat r.program leg i s t j G = some dc → ∀ j' o, FamCovered dc.1.family (Record.detTreeE Cat K r i s t j' o G)
  | .equality cs, j, G, dc, h, j', o => by
      simp only [detTree] at h
      simp only [Record.detTreeE]
      exact detForest_cover i s cs j G dc h j' o
  | .crossing _ p inv c, j, G, dc, h, j', o => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨dc', h', rfl⟩ := h
      simp only [Record.detTreeE]
      exact famCovered_crossWraps Cat r s _ _ _ _ (detTree_cover i s c j _ dc' h' j' _)
  | .readout _ k p d, j, G, dc, h, j', o => by
      simp only [detTree, Option.map_eq_some_iff] at h
      obtain ⟨D, h', rfl⟩ := h
      simp only [Record.detTreeE]
      exact detRead_cover Cat K r leg i s k d p j G D h' o
  | .corner _, j, G, dc, h, j', o => by simp [detTree] at h

theorem detForest_cover (i : ℕ) (s : Bool) : ∀ (ts : RForest) (j : ℕ) (G : List ℕ) (dc : Disc Letter (Piece P) × ℕ),
    detForest Cat r.program leg i s ts j G = some dc →
      ∀ j' o, FamCovered dc.1.family (Record.detForestE Cat K r i s ts j' o G)
  | .nil, j, G, dc, h, j', o => by simp [detForest] at h
  | .cons t .nil, j, G, dc, h, j', o => by
      simp only [detForest] at h
      simp only [Record.detForestE]
      exact detTree_cover i s t j G dc h j' o
  | .cons t (.cons t' ts), j, G, dc, h, j', o => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, _, tj, htj, rj, hrj, rfl⟩ := h
      simp only [Record.detForestE]
      have hR := detForest_cover i s (.cons t' ts) _ G rj hrj
        (((Cat.treeMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
          i s t (j' + 1)).map Prod.snd).getD 0) (o + 6)
      have hT := detTree_cover i s t (j + 1) _ tj htj (j' + 1)
        (o + 6 + ((Cat.forestMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
          i s (.cons t' ts) (((Cat.treeMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r)
            (Record.runStarts Cat K r)) i s t (j' + 1)).map Prod.snd).getD 0)).map fun x => leafCount x.1).getD 0)
      have hf : (eqDisc Cat r.program s dup rj.1 tj.1).family =
          (eqDisc Cat r.program s dup rj.1 tj.1, []) ::
            ((rj.1.family.map fun e => (e.1, [Step.compR, Step.tens_l] ++ e.2)) ++
              tj.1.family.map fun e => (e.1, [Step.compR, Step.tens_r, Step.tens_l] ++ e.2)) := by
        simp [eqDisc, Disc.family, Body.family, Function.comp_def]
      rw [hf]
      exact famCovered_cons_none rfl (famCovered_append (famCovered_prefE hR _) (famCovered_prefE hT _))
end

/-! ## The nodes of the expressions -/

/-- **The entries of the node `i` cover its families**: every wrap and bend of the family of its disc and of its
construction (C1) has an entry. -/
def Record.CovAt (i o : ℕ) : Prop :=
  (∀ Δ, (Record.partsAt Cat leg K r i).disc = some Δ → FamCovered Δ.family (Record.wrapEs Cat K r leg i o).1) ∧
    (∀ b, (Record.partsAt Cat leg K r i).body = some b → FamCovered b.family (Record.wrapEs Cat K r leg i o).2)

theorem cov_discParts {d : Disc Letter (Piece P)} {E : List GeomEntry} (h : FamCovered d.family E) :
    (∀ Δ, (discParts d).disc = some Δ → FamCovered Δ.family E) ∧
      (∀ b, (discParts d).body = some b → FamCovered b.family (prefE [Step.tens_l] E)) := by
  refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
  · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact h
  · simp only [discParts, Option.some.injEq] at hb; subst hb
    simpa [Body.family, prefE] using famCovered_prefE h [Step.tens_l]

theorem partsAt_of_ge {i : ℕ} (hi : r.exprs.length ≤ i) : Record.partsAt Cat leg K r i = ⟨none, none, none⟩ := by
  unfold Record.partsAt
  have := partsFrom_eq Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) [] r.exprs
  simp only [List.length_nil] at this
  rw [this, List.getD_eq_default _ _ (by rw [length_foldApp]; exact hi)]

theorem cov_compParts (na nb : NodeParts P) {E : List GeomEntry}
    (h : ∀ b, nb.body = some b → FamCovered b.family E) :
    (∀ Δ, (compParts Cat r.program na nb).disc = some Δ → FamCovered Δ.family (prefE [Step.compR] E)) ∧
      (∀ b, (compParts Cat r.program na nb).body = some b →
        FamCovered b.family (prefE [Step.tens_l] (prefE [Step.compR] E))) := by
  unfold compParts
  split
  · rename_i l b hl hb
    split_ifs
    · apply cov_discParts
      have hf : (Disc.local (l.src (plusKinds Cat r.program)) (some l) b).family =
          (Disc.local (l.src (plusKinds Cat r.program)) (some l) b, []) ::
            b.family.map fun e => (e.1, [Step.compR] ++ e.2) := by
        simp [Disc.family]
      rw [hf]
      exact famCovered_cons_none rfl (famCovered_prefE (h b hb) _)
    · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem Record.wrapEs_cover : ∀ i o, Record.CovAt Cat K r leg i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.CovAt, partsAt_of_ge Cat K r leg (Nat.le_of_not_lt hi)]
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hsub : ∀ (a : ℕ) (p : List Step),
      (∀ Δ, (Record.envParts Cat K r leg i a).disc = some Δ →
        FamCovered Δ.family (if a < i then Record.wrapEs Cat K r leg a (Record.childOff Cat K r i p o) else ([], [])).1) ∧
      (∀ b, (Record.envParts Cat K r leg i a).body = some b →
        FamCovered b.family (if a < i then Record.wrapEs Cat K r leg a (Record.childOff Cat K r i p o) else ([], [])).2) := by
    intro a p
    by_cases ha : a < i
    · simp only [Record.envParts, if_pos ha]
      exact ih a ha _
    · simp only [Record.envParts, if_neg ha]
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  rw [Record.CovAt, partsAt_eq Cat leg K r i hi, Record.wrapEs, dif_pos hi]
  change (∀ Δ, (nodeParts Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
      (Record.envParts Cat K r leg i) i r.exprs[i]).disc = some Δ → _) ∧
    (∀ b, (nodeParts Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r)
      (Record.envParts Cat K r leg i) i r.exprs[i]).body = some b → _)
  simp only [dite_eq_ite]
  generalize r.exprs[i] = E
  cases E with
  | cup p =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
      · simp only [Option.some.injEq] at hΔ; subst hΔ
        intro e he S hS
        simp only [Disc.family, List.mem_singleton] at he; subst he
        simp only [Disc.str, Option.some.injEq] at hS; subst hS
        exact ⟨_, List.mem_singleton_self _⟩
      · simp only [Option.some.injEq] at hb; subst hb
        intro e he S hS
        simp only [Body.family, Disc.family, List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at he
        subst he
        simp only [Disc.str, Option.some.injEq] at hS; subst hS
        exact ⟨ownKey (Cat.flatAddr r.program p, false) o, by simp [prefE]⟩
  | ident p =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => by simp at hΔ, fun b hb => ?_⟩
      simp only [Option.some.injEq] at hb; subst hb
      exact famCovered_nil _
  | close a n p =>
      simp only [nodeParts]
      split
      · rename_i da cd hda hcd
        exact cov_discParts (by
          intro e he S hS
          simp only [Disc.family, List.mem_cons, List.mem_map] at he
          rcases he with rfl | ⟨e₀, he₀, rfl⟩
          · simp [Disc.str] at hS
          obtain ⟨k, hk⟩ := (hsub a [Step.compL]).1 da hda e₀ he₀ S hS
          exact ⟨k, List.mem_map.mpr ⟨_, hk, rfl⟩⟩)
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | scalar c a =>
      simp only [nodeParts]
      simpa using hsub a []
  | fixed t sr tg =>
      simp only [nodeParts]
      split
      · refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          intro e he S hS
          simp [Disc.family, Body.family] at he; subst he; simp [Disc.str] at hS
        · simp only [localParts, Option.some.injEq] at hb; subst hb
          intro e he S hS
          simp [Disc.family, Body.family] at he; subst he; simp [Disc.str] at hS
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | fixedMap t sr tg =>
      simp only [nodeParts]
      split
      · refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
        · simp only [localParts, Option.some.injEq] at hΔ; subst hΔ
          intro e he S hS
          simp [Disc.family, Body.family] at he; subst he; simp [Disc.str] at hS
        · simp only [localParts, Option.some.injEq] at hb; subst hb
          intro e he S hS
          simp [Disc.family, Body.family] at he; subst he; simp [Disc.str] at hS
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | juxt a b =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        have hf : (Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil))).family =
            (Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)), []) ::
              ((da.family.map fun e => (e.1, [Step.tens_l] ++ e.2)) ++
                db.family.map fun e => (e.1, [Step.tens_r, Step.tens_l] ++ e.2)) := by
          simp [Disc.family, Body.family, Function.comp_def]
        rw [hf]
        exact famCovered_cons_none rfl (famCovered_append
          (famCovered_prefE ((hsub a [Step.tens_l]).1 da hda) _) (famCovered_prefE ((hsub b [Step.tens_r]).1 db hdb) _))
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        have := famCovered_bodyAppend ((hsub a [Step.tens_l]).2 ba hba) ((hsub b [Step.tens_r]).2 bb hbb)
        simpa [prefE, hba] using this
  | mtensor a b =>
      simp only [nodeParts]
      refine ⟨fun Δ hΔ => ?_, fun bd hbd => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
        obtain ⟨da, hda, db, hdb, rfl⟩ := hΔ
        have hf : (Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil))).family =
            (Disc.local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)), []) ::
              ((da.family.map fun e => (e.1, [Step.tens_l] ++ e.2)) ++
                db.family.map fun e => (e.1, [Step.tens_r, Step.tens_l] ++ e.2)) := by
          simp [Disc.family, Body.family, Function.comp_def]
        rw [hf]
        exact famCovered_cons_none rfl (famCovered_append
          (famCovered_prefE ((hsub a [Step.tens_l]).1 da hda) _) (famCovered_prefE ((hsub b [Step.tens_r]).1 db hdb) _))
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbd
        obtain ⟨ba, hba, bb, hbb, rfl⟩ := hbd
        have := famCovered_bodyAppend ((hsub a [Step.tens_l]).2 ba hba) ((hsub b [Step.tens_r]).2 bb hbb)
        simpa [prefE, hba] using this
  | apply m a =>
      simp only [nodeParts]
      have := cov_compParts Cat r (Record.envParts Cat K r leg i a) (Record.envParts Cat K r leg i m)
        (hsub m [Step.compR]).2
      simpa using this
  | mcomp a b =>
      simp only [nodeParts, regroupParts]
      rcases hA : (Record.envParts Cat K r leg i a).disc with _ | Δa <;>
        rcases hB : (Record.envParts Cat K r leg i b).port with _ | tb <;>
        rcases hT : (r.exprLegs K b).map Prod.snd with _ | T <;> simp only [] <;>
        first
        | (by_cases hc : tb.atoms = 0 ∧ GapsOK Cat r.program Δa T
           · simp only [if_pos hc]
             exact cov_discParts (by simpa using (hsub a [Step.compL]).1 Δa hA)
           · simp only [if_neg hc]
             simpa using cov_compParts Cat r _ _ (hsub b [Step.compR]).2)
        | simpa using cov_compParts Cat r _ _ (hsub b [Step.compR]).2
  | bend a n =>
      simp only [nodeParts]
      split
      · rename_i da c hda hc
        apply cov_discParts
        intro e he S hS
        simp only [Disc.family, Body.family, List.map_append, List.map_nil, List.append_nil, List.map_map,
          List.mem_cons, List.mem_map, Function.comp] at he
        rcases he with rfl | ⟨e₀, he₀, rfl⟩
        · simp [Disc.str] at hS
        obtain ⟨k, hk⟩ := (hsub a [Step.compR, Step.tens_r]).1 da hda e₀ he₀ S hS
        exact ⟨k, List.mem_map.mpr ⟨_, hk, rfl⟩⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotate a k =>
      simp only [nodeParts]
      rcases hA : (Record.envParts Cat K r leg i a).disc with _ | da <;>
        rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) with _ | c <;> simp only []
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      apply cov_discParts
      intro e he S hS
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · simp [Disc.str] at hS
      rcases family_wrapItems Cat r.program c.1 da e₀ he₀ S hS with ⟨j, hj, h1, h2⟩ | ⟨e', he', h1, h2⟩
      · exact ⟨ownKey ((dualPorts (Cat.ports r.program c.1)).getD j (0, false)) (o + 2 * j),
          List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by
            simp only [h1, h2, List.singleton_append]⟩)⟩
      · obtain ⟨k', hk'⟩ := (hsub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 da hA e' he' S h2
        exact ⟨k', List.mem_append_left _ (List.mem_map.mpr ⟨_, hk', by simp [h1]⟩)⟩
  | placeCup p a n =>
      simp only [nodeParts]
      rcases hC : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) with _ | c <;>
        rcases hA : (Record.envParts Cat K r leg i a).disc with _ | da <;> simp only [hA, Option.map_none,
          Option.map_some]
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      have hI := famCovered_insertCups (K := plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
        (cupBlocks Cat r.program p (Record.gapPlan Cat K r)) (wrapBlockKey Cat r
          (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o) p false
          (wrapCuts (Cat.flatW (r.program.word p)).length 0
            (Record.gapPlan Cat K r ++ (Record.gapPlan Cat K r).map ((Cat.flatW (r.program.word p)).length + ·))))
        _ ((hsub a [Step.compL]).1 da hA)
      refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
      · simp only [Option.some.injEq] at hΔ; subst hΔ; simpa using hI
      · simp only [Option.some.injEq] at hb; subst hb
        simpa [Body.family, prefE] using famCovered_prefE hI [Step.tens_l]
  | detached t w =>
      simp only [nodeParts]
      split
      · rename_i m hm
        simp only [hm]
        split
        · rename_i Δ hΔ
          apply cov_discParts
          unfold detachedDisc at hΔ
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
          obtain ⟨incl, _, one, _, dt, hdt, two, _, rfl⟩ := hΔ
          have hT := detTree_cover Cat K r leg i (Cat.side m) t 2 _ dt hdt 2
            (o + (Cat.wl m).length + 10)
          have hf : (Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
              (.disc dt.1 .nil)).family =
              (Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
                (.disc dt.1 .nil), []) :: dt.1.family.map fun e => (e.1, [Step.compR, Step.tens_l] ++ e.2) := by
            simp [Disc.family, Body.family, Function.comp_def]
          rw [hf]
          exact famCovered_cons_none rfl (famCovered_prefE hT _)
        · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | transport p w inv =>
      simp only [nodeParts]
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | rotMap tR tL j k =>
      simp only [nodeParts]
      split
      · rename_i Δ hΔ
        unfold rotMapDisc at hΔ
        rcases hdJ : (Record.envParts Cat K r leg i j).disc with _ | dJ
        · simp [hdJ] at hΔ
        rcases hR : r.exprLegs K tR with _ | lR
        · simp [hdJ, hR] at hΔ
        rcases hL : r.exprLegs K tL with _ | lL
        · simp [hdJ, hR, hL] at hΔ
        rcases hJ : r.exprLegs K j with _ | lJ
        · simp [hdJ, hR, hL, hJ] at hΔ
        simp only [hdJ, hR, hL, hJ] at hΔ ⊢
        rcases hcJ : splitItems r.program k lJ.2 with _ | cJ
        · simp [hcJ] at hΔ
        rcases hcR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR
        · simp [hcJ, hcR] at hΔ
        rcases hcL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL
        · simp [hcJ, hcR, hcL] at hΔ
        rcases hcLt : splitItems r.program k lL.2 with _ | cLt
        · simp [hcJ, hcR, hcL, hcLt] at hΔ
        rcases hcRt : splitItems r.program k lR.2 with _ | cRt
        · simp [hcJ, hcR, hcL, hcLt, hcRt] at hΔ
        simp only [hcJ, hcR, hcL, hcLt, hcRt] at hΔ ⊢
        split_ifs at hΔ with hall
        · rcases hoR : rotSidePieces Cat r.program leg K i 0 3
              (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
              (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR
          · simp [hoR] at hΔ
          rcases hoL : rotSidePieces Cat r.program leg K i 1 2
              (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
              (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL
          · simp [hoR, hoL] at hΔ
          simp only [hoR, hoL, Option.some.injEq] at hΔ ⊢
          subst hΔ
          exact cov_discParts (famCovered_rotDisc Cat r.program cJ.1 cJ.2
            ((hsub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1 dJ hdJ) _)
      · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- **Every wrap and every bend of the pruned family of the disc of a node has an entry**, at its position with its
string. -/
theorem Record.wrapEs_pruned_cover {i o : ℕ} {Δ : Disc Letter (Piece P)} (hΔ : Record.discAt Cat leg K r i = some Δ)
    (leaf : Disc Letter (Piece P) → Bool) {e : Disc Letter (Piece P) × List Step} (he : e ∈ discPrunedFamily leaf Δ)
    {S : Word} (hS : e.1.str = some S) : ∃ k, (e.2, S, k) ∈ (Record.wrapEs Cat K r leg i o).1 :=
  (Record.wrapEs_cover Cat K r leg i o).1 Δ hΔ e (mem_family_of_mem_discPruned leaf Δ e he) S hS

/-- **The keys of the entries of the disc of a node** with a string that is not empty: positions and keys (a wrap by
the empty string has no bijection `a_o` to read). -/
def Record.wrapKeys (i o : ℕ) : List (List Step × OccKey) :=
  (Record.wrapEs Cat K r leg i o).1.filterMap fun e => if e.2.1 = [] then none else some (e.1, e.2.2)

theorem Record.mem_wrapKeys {i o : ℕ} {y : List Step × OccKey} :
    y ∈ Record.wrapKeys Cat K r leg i o ↔ ∃ x ∈ (Record.wrapEs Cat K r leg i o).1, x.2.1 ≠ [] ∧ (x.1, x.2.2) = y := by
  unfold Record.wrapKeys
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    by_cases h0 : x.2.1 = []
    · simp [h0] at h
    · simp only [h0, if_false, Option.some.injEq] at h
      exact ⟨x, hx, h0, h⟩
  · rintro ⟨x, hx, h0, h⟩
    exact ⟨x, hx, by simp [h0, h]⟩

/-- **Every wrap of the pruned family of the disc of a node by a string that is not empty has a key at its
position**: the first key at its position is found. -/
theorem Record.wrapKeys_find {i o : ℕ} {Δ : Disc Letter (Piece P)} (hΔ : Record.discAt Cat leg K r i = some Δ)
    (leaf : Disc Letter (Piece P) → Bool) {e : Disc Letter (Piece P) × List Step} (he : e ∈ discPrunedFamily leaf Δ)
    {S : Word} (hS : e.1.str = some S) (hne : S ≠ []) :
    ∃ k, (Record.wrapKeys Cat K r leg i o).find? (fun x => decide (x.1 = e.2)) = some (e.2, k) := by
  obtain ⟨k, hk⟩ := Record.wrapEs_pruned_cover Cat K r leg hΔ leaf he hS
  have hm : (e.2, k) ∈ Record.wrapKeys Cat K r leg i o :=
    (Record.mem_wrapKeys Cat K r leg).mpr ⟨_, hk, hne, rfl⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun x : List Step × OccKey => decide (x.1 = e.2)).mpr ⟨_, hm, decide_eq_true rfl⟩)
  have h1 : y.1 = e.2 := by simpa using List.find?_some hy
  exact ⟨y.2, by rw [hy, ← h1]⟩

end SymPlGH.Paper.Section14Composite
