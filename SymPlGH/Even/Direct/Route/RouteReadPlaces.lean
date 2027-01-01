module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripReads
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly

/-!
# The places of the readings of the island cores among the labels, at the route

See Lemma 14.36 (at an island coefficient, and the direction fibres: the second segment of the labels of
the fold of the supports) and Lemma 12.4. At every leaf and local composite reached in the walk of a
core, the read descriptor at the
place of the root token of its reading (`descPos` by the root token of the core and that token) is the descriptor of
its reading among those of the core, before the readings of the word subdivisions; at every word subdivision and
column the direction descriptor at its place (`dirDescPos`) is its descriptor. With the codes of the shapes and the
labels of the readings, these give the places of the readings of the core (`coreReadPlaces_route`, `CoreReadPlaces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken finTypeBits)

/-- The first position of a test in a concatenation is in the first part when the first part passes the test. -/
theorem findIdx_append_of_exists {α : Type} (p : α → Bool) :
    ∀ (l₁ l₂ : List α), (∃ x ∈ l₁, p x = true) → (l₁ ++ l₂).findIdx p = l₁.findIdx p
  | [], _, ⟨_, hx, _⟩ => absurd hx (List.not_mem_nil)
  | a :: l₁, l₂, ⟨x, hx, hp⟩ => by
      rw [List.cons_append, List.findIdx_cons, List.findIdx_cons]
      by_cases ha : p a = true
      · simp [ha]
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hp ha
        · simp [ha, findIdx_append_of_exists p l₁ l₂ ⟨x, hx, hp⟩]

/-- **At the place of the tokens of a read descriptor without a variable lies the descriptor**, when the read
descriptors have distinct tokens and the readings of the word subdivisions follow them. -/
theorem descPos_withStrips {Ξ : Type} {l : List (ℕ × ℕ × Ξ)} (hnd : (l.map fun d => (d.1, d.2.1)).Nodup)
    (l₂ : List (ℕ × ℕ × (Ξ × Option ℕ))) {d : ℕ × ℕ × Ξ} (hd : d ∈ l) :
    (l.map (fun d => (d.1, d.2.1, (d.2.2, (none : Option ℕ)))) ++ l₂)[descPos
      (l.map (fun d => (d.1, d.2.1, (d.2.2, (none : Option ℕ)))) ++ l₂) d.1 d.2.1]? =
        some (d.1, d.2.1, (d.2.2, (none : Option ℕ))) := by
  obtain ⟨h, hget⟩ := descPos_spec hnd hd
  have hex : ∃ x ∈ l.map (fun d => (d.1, d.2.1, (d.2.2, (none : Option ℕ)))),
      decide (x.1 = d.1 ∧ x.2.1 = d.2.1) = true :=
    ⟨_, List.mem_map.mpr ⟨d, hd, rfl⟩, by simp⟩
  unfold descPos
  have hfun : ((fun x : ℕ × ℕ × (Ξ × Option ℕ) => decide (x.1 = d.1 ∧ x.2.1 = d.2.1)) ∘
      fun d' : ℕ × ℕ × Ξ => (d'.1, d'.2.1, (d'.2.2, (none : Option ℕ)))) =
        fun x : ℕ × ℕ × Ξ => decide (x.1 = d.1 ∧ x.2.1 = d.2.1) := by
    funext x
    rfl
  have hlt : l.findIdx (fun x => decide (x.1 = d.1 ∧ x.2.1 = d.2.1)) < l.length := h
  have hget' : l[l.findIdx (fun x => decide (x.1 = d.1 ∧ x.2.1 = d.2.1))] = d := hget
  rw [findIdx_append_of_exists _ _ _ hex, List.findIdx_map, hfun, List.getElem?_append_left (by simpa using hlt),
    List.getElem?_map, List.getElem?_eq_getElem hlt, hget']
  rfl

section Route

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
  {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : SymPlGH.Record.Direct.DecoProgram}
  {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
  {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b}
  {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ} {d' : ℕ}
  {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {Context : Type} {bits : BitEncoding Context} {qq r : ℕ} {arity : Context → ℕ} {x : Context}
  {Wk : CoreWalk R' R₀.signature H d' mv (Fin (arity x) → Fin qq)} {Ev : CoreEval Wk M' hsize' Λ' val'} {nC : ℕ}
  {carries : Fin R₀.signature.coupons → Bool}
  {locLP stripLP leafLP : Program ℕ Bool SymPlGH.Record.Direct.CompileProg.NB SymPlGH.Record.Direct.CompileProg.BB}
  {localL stripL leafL : ℕ → Bool} {Kmax Omax : ℕ}

/-- **The places of the readings of a core among the labels, at the route** (Section 12): with the
read descriptors and the direction descriptors of the visited cores, the readings of the word subdivisions after
them, the places `descPos` of the tokens of a reading and `dirDescPos` of the token of a word subdivision and a column,
the codes of the shapes and the labels of the readings and of the directions at the visits. -/
theorem coreReadPlaces_route
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l) (island : CExpr R₀.signature → Bool) (ρ₀ σ₀ : H)
    (ok : H → Fin M'.blocks → Prop) (D : (Fin (arity x) → Fin qq) → Prop)
    (turnsL turnsProgram : CExpr R₀.signature → ℕ → H → (Fin (arity x) → Fin qq) → List (Fin d'))
    (ξ : ℕ → CoreShape Kmax Omax) (shapeAt : ℕ → H → CoreShape Kmax Omax) (ξIn : CoreShape Kmax Omax)
    (Lb : DescLabels bits qq r arity (readDescBits (finTypeBits (CoreShape Kmax Omax))) (dirDescBits M'.blocks))
    (hread : Lb.readP.run x = (visitedCores Wk.inProgram Wk.outP carries island c ρ₀ σ₀).flatMap
      (coreReadDescs Wk.inProgram Wk.outP carries (isLeafC leafL)
        (fun t => (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, t)) shapeAt ξIn))
    (hdirs : Lb.dirP.run x = (visitedCores Wk.inProgram Wk.outP carries island c ρ₀ σ₀).flatMap
      (coreDirDescs Wk.inProgram Wk.outP carries (isLeafC leafL)
        (fun t => (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, t)) M'.blocks))
    (hvals : ∀ dsc, Lb.valsProgram.run dsc = shapeCodes readers d' r dsc.2.2)
    (sP : Program Context (List (ℕ × ℕ × (CoreShape Kmax Omax × Option ℕ))) bits
      (listBitEncoding (stripDescBits (finTypeBits (CoreShape Kmax Omax)))))
    (valsS : List (Fin r)) (stripLab : (x : Context) → ℕ → (Fin (arity x) → Fin qq) → Fin r)
    (stripQ : Program ((Context × ℕ) × List (Fin qq)) (Fin r) (labelQueryBits bits qq) (finBitEncoding r))
    (stripRead : ∀ x p (a : Fin (arity x) → Fin qq), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)
    {v : CoreVisit.Of Wk} {cl U : CExpr R₀.signature} {tq β pc wU : ℕ}
    (hcore : (pc, U, tq, (CoreVisit.armCR Wk v cl U).row.ρ) ∈ visitedCores Wk.inProgram Wk.outP carries island c ρ₀ σ₀)
    (hU : SubAt c 0 0 U tq wU)
    (hshape : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      (coreKind localL stripL leafL w.row.node = .leaf ∨ coreKind localL stripL leafL w.row.node = .local) →
        shapeAt (rootAt tv w.row.node) w.row.ρ = ξ (rootAt tv w.row.node))
    (tokOfBlock : ℕ → ℕ)
    (htok : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → (coreKind localL stripL leafL (.comp f g) = .local ∨
        coreKind localL stripL leafL (.comp f g) = .strip) →
          tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f) = rootAt tv (.comp f g))
    (hlabLeaf : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf → ∀ z, D z →
        (Lb.labR x (pc, rootAt tv w.row.node, ξ (rootAt tv w.row.node)) z : ℕ) =
          valueCode readers d' (ξ (rootAt tv w.row.node))
            (coreLeafValue Wk.code w (turnsProgram w.row.node w.row.off w.row.ρ z) z))
    (hlabLocal : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β)
      (w, tv, st) → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local → ∀ z, D z →
        (Lb.labR x (pc, rootAt tv (.comp f g), ξ (rootAt tv (.comp f g))) z : ℕ) =
          valueCode readers d' (ξ (rootAt tv (.comp f g)))
            (coreLocalValue Wk.code w f (turnsL f w.row.off w.row.ρ z) z))
    (hdir : coreDirN Ev.P + 1 ≤ r)
    (hlabDir : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β)
      (w, tv, st) → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z,
        CoreVisit.entryNZ Wk Ev ok D w col z →
          Lb.labD x (pc, rootAt tv (.comp f g), col) z = Fin.castLE hdir (dirLabel Wk Ev w col z)) :
    CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ
      (fun t => descPos ((withStrips Lb sP valsS stripLab stripQ stripRead).readP.run x) pc t)
      (fun blk col => dirDescPos ((withStrips Lb sP valsS stripLab stripQ stripRead).dirP.run x) pc (tokOfBlock blk)
        col)
      tokOfBlock ((withStrips Lb sP valsS stripLab stripQ stripRead).readP.run x)
      (withStrips Lb sP valsS stripLab stripQ stripRead).valsProgram.run
      ((withStrips Lb sP valsS stripLab stripQ stripRead).labR x)
      ((withStrips Lb sP valsS stripLab stripQ stripRead).dirP.run x)
      ((withStrips Lb sP valsS stripLab stripQ stripRead).labD x) hdir (CoreVisit.armCR Wk v cl U, tq, β) := by
  set kindAt := fun t => (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, t)
  have hnd := readDescs_keys_nodup Wk.inProgram Wk.outP carries island (isLeafC leafL) kindAt shapeAt ξIn c ρ₀ σ₀
  have hsub : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      ∃ vv, SubAt c 0 0 w.row.node tv vv := fun w tv st hR =>
    walkVisits_subAt carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
      (fun p => p.2.1) (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk)
      (CoreVisit.atTR Wk Ev leafL nC carries) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) ⟨wU, hU⟩ hR
  have hkind : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      kindAt (rootAt tv w.row.node) = coreNodeKindCode (coreKind localL stripL leafL w.row.node) := by
    intro w tv st hR
    obtain ⟨vv, hs⟩ := hsub w tv st hR
    exact routeKindP_kind he hlocL hstripL hleafL SubAt.refl _ tv vv hs
  have hread' : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      (coreKind localL stripL leafL w.row.node = .leaf ∨ coreKind localL stripL leafL w.row.node = .local) →
      ((withStrips Lb sP valsS stripLab stripQ stripRead).readP.run x)[descPos
          ((withStrips Lb sP valsS stripLab stripQ stripRead).readP.run x) pc (rootAt tv w.row.node)]? =
        some (pc, rootAt tv w.row.node, (ξ (rootAt tv w.row.node), none)) := by
    intro w tv st hR hc
    have hk : kindAt (rootAt tv w.row.node) = 0 ∨ kindAt (rootAt tv w.row.node) = 1 := by
      rcases hc with hc | hc
      · exact Or.inl (by rw [hkind w tv st hR, hc]; rfl)
      · exact Or.inr (by rw [hkind w tv st hR, hc]; rfl)
    have hsite := coreReached_site Wk Ev leafL nC carries hR rfl
    have hm := visit_mem_coreReadDescs Wk.inProgram Wk.outP carries (isLeafC leafL) kindAt shapeAt ξIn
      (pc, U, tq, (CoreVisit.armCR Wk v cl U).row.ρ) hsite hk
    have hm' := mem_readDescs Wk.inProgram Wk.outP carries island (isLeafC leafL) kindAt shapeAt ξIn hcore hm
    rw [withStrips_readP_run, hread]
    have h := descPos_withStrips hnd (sP.run x) hm'
    simpa [hshape w tv st hR hc] using h
  refine ⟨?_, ?_, ?_⟩
  · intro w tv st hR hk
    refine ⟨_, hread' w tv st hR (Or.inl hk), ?_, fun z hz => ?_⟩
    · show (withStrips Lb sP valsS stripLab stripQ stripRead).valsProgram.run _ = _
      simp [withStrips, hvals]
    · show ((withStrips Lb sP valsS stripLab stripQ stripRead).labR x _ z : ℕ) = _
      simpa [withStrips] using hlabLeaf w tv st hR hk z hz
  · intro w tv st f g hR hn hk
    rw [htok w tv st f g hR hn (Or.inl hk)]
    have h := hread' w tv st hR (Or.inr (by rw [hn]; exact hk))
    rw [hn] at h
    refine ⟨_, h, ?_, fun z hz => ?_⟩
    · simp [withStrips, hvals]
    · simpa [withStrips] using hlabLocal w tv st f g hR hn hk z hz
  · intro w tv st f g hR hn hk col
    have hk2 : kindAt (rootAt tv w.row.node) = 2 := by rw [hkind w tv st hR, hn, hk]; rfl
    rw [htok w tv st f g hR hn (Or.inr hk)]
    have hsite := coreReached_site Wk Ev leafL nC carries hR rfl
    have hm := visit_mem_coreDirDescs Wk.inProgram Wk.outP carries (isLeafC leafL) kindAt M'.blocks
      (pc, U, tq, (CoreVisit.armCR Wk v cl U).row.ρ) hsite hk2 col
    have hm' := mem_dirDescs Wk.inProgram Wk.outP carries island (isLeafC leafL) kindAt M'.blocks hcore hm
    rw [← hdirs] at hm'
    rw [hn] at hm'
    dsimp only at hm'
    obtain ⟨hlt, hget⟩ := dirDescPos_spec hm'
    refine ⟨(pc, rootAt tv (.comp f g), col), ?_, fun z hz => hlabDir w tv st f g hR hn hk col z hz⟩
    show (Lb.dirP.run x)[dirDescPos (Lb.dirP.run x) pc (rootAt tv (.comp f g)) col]? = _
    rw [List.getElem?_eq_getElem hlt, hget]

end Route

end SymPlGH.Evaluation.Odd.Record.EvenProg
