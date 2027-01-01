module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameExpand

/-!
# The expansion of an old node over an extended program, renamed

`nodePlus_ren`: over an extended program, the expansion of a node of the expressions whose program nodes lie on the
old program, whose items below lie on it and which the catalogue covers, from the renamed expansions of the earlier
nodes, is its old expansion renamed by `PlusCatalogue.plusRen`. `plusFrom_ren`: so are the expansions of all old nodes
of a record whose expressions are extended.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {ws ws' : WordProgram}

local notation "σ" => Cat.plusRen ws ws'

variable {leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

theorem idPorts_ren_app (h : Cat.ProgExt ws ws') (A B : List (ℕ × Bool)) (hA : ∀ p ∈ A, p.1 < Cat.n1 ws)
    (hB : ∀ p ∈ B, p.1 < Cat.n1 ws) :
    Cat.idPorts ws' (A.map (renamePort σ) ++ B.map (renamePort σ)) = renameP σ (Cat.idPorts ws (A ++ B)) := by
  rw [← List.map_append]
  exact idPorts_ren Cat h.flat _ (fun p hp => by rcases List.mem_append.mp hp with hp | hp; exacts [hA p hp, hB p hp])

theorem splitItems_on {n : ℕ} {l : List Item} {c : List Item × List Item} (hs : splitItems ws n l = some c)
    (hl : ∀ it ∈ l, it.InProgram ws) : (∀ it ∈ c.1, it.InProgram ws) ∧ ∀ it ∈ c.2, it.InProgram ws :=
  ⟨fun it hit => hl it (mem_of_splitItems hs it (Or.inl hit)), fun it hit => hl it (mem_of_splitItems hs it (Or.inr hit))⟩

theorem on_app {l₁ l₂ : List Item} (h₁ : ∀ it ∈ l₁, it.InProgram ws) (h₂ : ∀ it ∈ l₂, it.InProgram ws) :
    ∀ it ∈ l₁ ++ l₂, it.InProgram ws := by
  intro it hit; rcases List.mem_append.mp hit with hit | hit; exacts [h₁ it hit, h₂ it hit]

theorem all_itemIsNode_ren (h : Cat.ProgExt ws ws') {l : List Item} (hl : ∀ it ∈ l, it.InProgram ws) :
    l.all (itemIsNode ws') = l.all (itemIsNode ws) := by
  induction l with
  | nil => rfl
  | cons it l ih =>
      simp only [List.all_cons]
      rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      congr 1
      cases it with
      | node i b =>
          have hi : i < ws.length := hl _ List.mem_cons_self
          simp [itemIsNode, hi, h.lt i hi]
      | wire a => rfl

theorem portWord_ren (h : Cat.ProgExt ws ws') (p : ℕ × Bool) :
    portWordAt (Cat.plusProgram ws') (renamePort σ p) = portWordAt (Cat.plusProgram ws) p := by
  simp [portWordAt, renamePort, word_progRename (Cat.plusProgram_progRename h.flat) p.1]

theorem portsWord_ren (h : Cat.ProgExt ws ws') (D : List (ℕ × Bool)) :
    Cat.portsWord ws' (D.map (renamePort σ)) = Cat.portsWord ws D := by
  simp only [PlusCatalogue.portsWord, List.flatMap_map]
  exact List.flatMap_congr fun p _ => portWord_ren h p

theorem trF_ren (h : Cat.ProgExt ws ws') : ∀ (D : List (ℕ × Bool)) (M : ℕ),
    Cat.trF ws' (D.map (renamePort σ)) M = Cat.trF ws D M
  | [], _ => rfl
  | a :: L, M => by simp only [List.map_cons, PlusCatalogue.trF, portWord_ren h a, trF_ren h L M]

theorem transB_ren (h : Cat.ProgExt ws ws') {a : ℕ × Bool} (ha : a.1 < Cat.n1 ws) {M : ℕ} (hM : (M, false) ∈ Cat.letters)
    (hN : (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) ∈ Cat.letters) :
    Cat.transB ws' (renamePort σ a) M = renameP σ (Cat.transB ws a M) := by
  have hw : portWordAt (Cat.plusProgram ws') (σ a.1, a.2) = portWordAt (Cat.plusProgram ws) a := portWord_ren h a
  simp only [PlusCatalogue.transB, renameP, renamePort, hw]
  rw [plusRen_transAddr _ _ ha _ _ hM, plusRen_transAddr _ _ ha _ _ hN]

theorem transF_ren (h : Cat.ProgExt ws ws') (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ p ∈ D, p.1 < Cat.n1 ws) → Cat.bank M →
      Cat.transF ws' (D.map (renamePort σ)) M = renameP σ (Cat.transF ws D M)
  | [], M, _, hM => by
      simp [PlusCatalogue.transF, renameP, renamePort, plusRen_leafAddr _ h.flat _ (hcl [] M hM).2]
  | [a], M, hD, hM => transB_ren h (hD a List.mem_cons_self) (hcl [] M hM).2 (hcl [] _ (hcl _ M hM).1).2
  | a :: b :: L, M, hD, hM => by
      have hL : ∀ p ∈ b :: L, p.1 < Cat.n1 ws := fun p hp => hD p (List.mem_cons_of_mem _ hp)
      have hbR := Cat.bank_trF (ws := ws) hcl (b :: L) M hM
      show CExpr.comp (.tensor (.identity (renamePort σ a)) (Cat.transF ws' ((b :: L).map (renamePort σ)) M))
          (.tensor (Cat.transB ws' (renamePort σ a) (Cat.trF ws' ((b :: L).map (renamePort σ)) M))
            (Cat.idPorts ws' ((b :: L).map (renamePort σ)))) = _
      rw [transF_ren h hcl (b :: L) M hL hM, trF_ren h, transB_ren h (hD a List.mem_cons_self) (hcl [] _ hbR).2
        (hcl [] _ (hcl _ _ hbR).1).2, idPorts_ren Cat h.flat _ hL]
      rfl

theorem sideE_ren (h : Cat.ProgExt ws ws') (hcl : Cat.BankClosed) {D : List (ℕ × Bool)} (hD : ∀ p ∈ D, p.1 < Cat.n1 ws)
    (ok : Bool) (wires : List Item) (tgtWires : List Item) (x : CExpr P.R.signature) :
    Cat.sideE ws' (D.map (renamePort σ)) ok wires tgtWires (renameP σ x) =
      renameP σ (Cat.sideE ws D ok wires tgtWires x) := by
  have hDd := dualPorts_low (Cat := Cat) _ hD
  unfold PlusCatalogue.sideE
  split_ifs with hok
  swap
  · rfl
  unfold PlusCatalogue.sideCore
  simp only [dualPorts_ren Cat h.flat, portsWord_ren h, trF_ren h]
  split
  · exact idPorts_ren Cat h.flat _ hD
  · rename_i a b
    have hW : ∀ y, Cat.wl a = [y] → y ∈ Cat.letters := fun y hy =>
      Cat.wl_listed a _ (by rw [hy]; exact List.mem_singleton_self _)
    split
    · rename_i N hN
      split_ifs with hc
      · obtain ⟨-, hbM, hrt, -⟩ := hc
        have hNt := hW _ hN
        have hMf := (hcl [] _ hbM).2
        have hMt : (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true) ∈ Cat.letters := by
          simpa using Cat.letters_dual _ hMf
        have hNf : (N, false) ∈ Cat.letters := by simpa using Cat.letters_dual _ hNt
        simp only [renameP, renamePort, plusRen_leafAddr _ h.flat _ hNt, plusRen_leafAddr _ h.flat _ hMf,
          plusRen_leafAddr _ h.flat _ hMt, plusRen_leafAddr _ h.flat _ hNf, idPorts_ren Cat h.flat _ hD,
          transF_ren h hcl D _ hD hbM]
      · rfl
    · rename_i M hM
      split_ifs with hb'
      · have hb := hb'.1
        have hMl := hW _ hM
        have hNl := (hcl [] _ (Cat.bank_trF (ws := ws) hcl (dualPorts D) M hb)).2
        simp only [renameP, renamePort, plusRen_leafAddr _ h.flat _ hMl, plusRen_leafAddr _ h.flat _ hNl,
          idPorts_ren Cat h.flat _ hD, cupPorts_ren Cat h.flat _ hD, capPorts_ren Cat h.flat _ hD,
          dualPorts_ren Cat h.flat, transF_ren h hcl (dualPorts D) M hDd hb]
      · rfl
    · rfl
  · rfl

/-- **The expansion of an old node over an extended program is its old expansion, renamed.** -/
theorem nodePlus_ren (h : Cat.ProgExt ws ws') (hL : Cat.LegRen ws ws' leg leg') (K : RecordKit)
    (hK : K.DetachedLocal) (legs : ℕ → Option (List Item × List Item))
    (hlegs : ∀ j x, legs j = some x → ItemsOn ws x) (env env' : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j, env' j = (env j).map (renameP σ)) (i : ℕ) (e : ENode) (hb : e.NodesBelow ws.length)
    (hc : Cat.NodeCovered ws K e) :
    Cat.nodePlus ws' leg' K legs env' i e = (Cat.nodePlus ws leg K legs env i e).map (renameP σ) := by
  have on1 : ∀ j x, legs j = some x → ∀ it ∈ x.1, it.InProgram ws :=
    fun j x hx it hit => hlegs j x hx it (List.mem_append_left _ hit)
  have on2 : ∀ j x, legs j = some x → ∀ it ∈ x.2, it.InProgram ws :=
    fun j x hx it hit => hlegs j x hx it (List.mem_append_right _ hit)
  cases e with
  | fixed t s g =>
      simp only [nodePlus, occSelAt, h.legWord s hb.1, h.legWord g hb.2]
      exact occAt_ren Cat h.flat hL i 0 _ _ _ (flatW_letters Cat _) (flatW_letters Cat _)
  | fixedMap t s g =>
      simp only [nodePlus, occSelAt, h.legWord s hb.1, h.legWord g hb.2]
      exact occAt_ren Cat h.flat hL i 0 _ _ _ (flatW_letters Cat _) (flatW_letters Cat _)
  | cup p => simp only [nodePlus, Option.map_some, renameP, renamePort, plusRen_flatAddr _ h.flat p hb]
  | ident p => simp only [nodePlus, Option.map_some, renameP, renamePort, plusRen_flatAddr _ h.flat p hb]
  | juxt a b => simp only [nodePlus, henv]; cases env a <;> cases env b <;> rfl
  | mtensor a b => simp only [nodePlus, henv]; cases env a <;> cases env b <;> rfl
  | apply m a => simp only [nodePlus, henv]; cases env a <;> cases env m <;> rfl
  | mcomp a b => simp only [nodePlus, henv]; cases env a <;> cases env b <;> rfl
  | scalar c a => simp only [nodePlus, henv]
  | placeCup p a n =>
      simp only [nodePlus, henv]
      cases hx : env a with
      | none => rfl
      | some x =>
        cases hla : legs a with
        | none => rfl
        | some la =>
          simp only [Option.map_some, Option.bind_some]
          rw [h.splitItems n la.2 (on2 a la hla)]
          cases hs : splitItems ws n la.2 with
          | none => rfl
          | some c =>
            obtain ⟨h1, h2⟩ := splitItems_on hs (on2 a la hla)
            simp only [Option.map_some, renameP, ports_ren h c.1 h1, ports_ren h c.2 h2,
              idPorts_ren Cat h.flat _ (ports_low (Cat := Cat) c.1 h1), idPorts_ren Cat h.flat _ (ports_low (Cat := Cat) c.2 h2), renamePort,
              plusRen_flatAddr _ h.flat p hb]
  | rotate a n =>
      simp only [nodePlus, henv]
      cases hx : env a with
      | none => rfl
      | some x =>
        cases hla : legs a with
        | none => rfl
        | some la =>
          simp only [Option.map_some, Option.bind_some]
          rw [h.splitItems n la.2 (on2 a la hla)]
          cases hs : splitItems ws n la.2 with
          | none => rfl
          | some c =>
            obtain ⟨h1, h2⟩ := splitItems_on hs (on2 a la hla)
            have l1 := ports_low (Cat := Cat) c.1 h1
            have l2 := ports_low (Cat := Cat) c.2 h2
            have ld := dualPorts_low (Cat := Cat) _ l1
            simp only [Option.map_some, renameP, ports_ren h c.1 h1, ports_ren h c.2 h2, dualPorts_ren Cat h.flat, idPorts_ren Cat h.flat _ l1,
              cupPorts_ren Cat h.flat _ ld, idPorts_ren Cat h.flat _ ld, capPorts_ren Cat h.flat _ l1,
              idPorts_ren_app h _ _ l2 l1]
  | bend a n =>
      simp only [nodePlus, henv]
      cases hx : env a with
      | none => rfl
      | some x =>
        cases hla : legs a with
        | none => rfl
        | some la =>
          simp only [Option.map_some, Option.bind_some]
          rw [h.splitItems n la.1 (on1 a la hla)]
          cases hs : splitItems ws n la.1 with
          | none => rfl
          | some c =>
            obtain ⟨h1, h2⟩ := splitItems_on hs (on1 a la hla)
            have l1 := ports_low (Cat := Cat) c.1 h1
            have l2 := ports_low (Cat := Cat) c.2 h2
            have ld := dualPorts_low (Cat := Cat) _ l1
            simp only [Option.map_some, renameP, ports_ren h c.1 h1, ports_ren h c.2 h2, dualPorts_ren Cat h.flat, idPorts_ren Cat h.flat _ l1,
              cupPorts_ren Cat h.flat _ ld, idPorts_ren Cat h.flat _ ld, idPorts_ren Cat h.flat _ l2]
  | close a n p =>
      simp only [nodePlus, henv]
      cases hx : env a with
      | none => rfl
      | some x =>
        cases hla : legs a with
        | none => rfl
        | some la =>
          simp only [Option.map_some, Option.bind_some]
          rw [h.splitItems n la.2 (on2 a la hla)]
          cases hs : splitItems ws n la.2 with
          | none => rfl
          | some c =>
            obtain ⟨h1, h2⟩ := splitItems_on hs (on2 a la hla)
            simp only [Option.bind_some]
            rw [h.word p hb, h.splitItems _ c.2 h2]
            cases hd : splitItems ws (2 * (ws.word p).length) c.2 with
            | none => rfl
            | some d =>
              obtain ⟨-, k2⟩ := splitItems_on hd h2
              simp only [Option.map_some, renameP, ports_ren h c.1 h1, ports_ren h d.2 k2,
                idPorts_ren Cat h.flat _ (ports_low (Cat := Cat) c.1 h1), idPorts_ren Cat h.flat _ (ports_low (Cat := Cat) d.2 k2), renamePort,
                plusRen_flatAddr _ h.flat p hb]
  | rotMap tR tL j k =>
      simp only [nodePlus, henv]
      cases hR : env tR with
      | none => rfl
      | some xR =>
      cases hLL : env tL with
      | none => simp
      | some xL =>
      cases hJ : env j with
      | none => simp
      | some xJ =>
      simp only [Option.map_some, Option.bind_some]
      cases hlR : legs tR with
      | none => rfl
      | some lR =>
      cases hlL : legs tL with
      | none => rfl
      | some lL =>
      cases hlJ : legs j with
      | none => rfl
      | some lJ =>
      simp only [Option.bind_some]
      have oR1 := on1 tR lR hlR
      have oL1 := on1 tL lL hlL
      have oL2 := on2 tL lL hlL
      have oJ2 := on2 j lJ hlJ
      rw [h.splitItems k lJ.2 oJ2, h.itemsWord lR.1 oR1, h.itemsWord lL.1 oL1, h.splitItems _ lR.1 oR1,
        h.splitItems _ lL.1 oL1, h.splitItems k lL.2 oL2]
      cases hcJ : splitItems ws k lJ.2 with
      | none => rfl
      | some cJ =>
      simp only [Option.bind_some]
      cases hcR : splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with
      | none => rfl
      | some cR =>
      simp only [Option.bind_some]
      cases hc_l : splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with
      | none => rfl
      | some cL =>
      simp only [Option.bind_some]
      cases hcLt : splitItems ws k lL.2 with
      | none => rfl
      | some cLt =>
      obtain ⟨j1, j2⟩ := splitItems_on hcJ oJ2
      obtain ⟨r1, r2⟩ := splitItems_on hcR oR1
      obtain ⟨c1, c2⟩ := splitItems_on hc_l oL1
      have oR2 := on2 tR lR hlR
      simp only [Option.bind_some]
      rw [h.splitItems k lR.2 oR2]
      cases hcRt : splitItems ws k lR.2 with
      | none => rfl
      | some cRt =>
      obtain ⟨-, t2⟩ := splitItems_on hcLt oL2
      have lj1 := ports_low (Cat := Cat) cJ.1 j1
      have lj2 := ports_low (Cat := Cat) cJ.2 j2
      have lrc := ports_low (Cat := Cat) (cR.1 ++ cL.1) (on_app r1 c1)
      have lr1 := ports_low (Cat := Cat) cR.1 r1
      have lt2 := ports_low (Cat := Cat) cLt.2 t2
      have ld := dualPorts_low (Cat := Cat) _ lj1
      simp only [Option.map_some, renameP, ports_ren h cJ.1 j1, ports_ren h cJ.2 j2,
        ports_ren h (cR.1 ++ cL.1) (on_app r1 c1), ports_ren h cR.1 r1, ports_ren h cLt.2 t2,
        dualPorts_ren Cat h.flat, cupPorts_ren Cat h.flat _ ld, idPorts_ren Cat h.flat _ ld,
        capPorts_ren Cat h.flat _ lj1, idPorts_ren Cat h.flat _ lj1, idPorts_ren Cat h.flat _ lrc,
        idPorts_ren Cat h.flat _ lr1, idPorts_ren Cat h.flat _ lt2, idPorts_ren_app h _ _ lj2 lj1,
        sideE_ren h hc.1 ld, all_itemIsNode_ren h j1]
  | transport p w inv =>
      obtain ⟨hp, hc'⟩ := hc
      have hfp := lowFlatAddr (Cat := Cat) p hp
      rcases hc' with ⟨M, nn, hw, hbank, -, hnn⟩ | ⟨N, nn, rfl, hin, hw, hbank, hround, -, -, hnn⟩
      · have hM : (M, false) ∈ Cat.letters := Cat.wl_listed _ _ (by rw [hw]; simp)
        have hN : (Cat.trW (if inv then WordNode.dualWord (Cat.flatW (ws.word p)) else Cat.flatW (ws.word p)) M,
            false) ∈ Cat.letters := Cat.wl_listed _ _ (by rw [hnn]; simp)
        simp only [nodePlus, h.word p hb, hw, hbank, if_true, ← plusRen_flatAddr _ h.flat p hp]
        cases inv
        · simp only [Bool.false_eq_true, if_false] at hN ⊢
          simp only [Option.map_some, renameP, renamePort,
            plusRen_transAddr _ _ hfp false _ hM, plusRen_transAddr _ _ hfp false _ hN]
        · simp only [if_true] at hN ⊢
          simp only [Option.map_some, renameP, renamePort, plusRen_leafAddr _ h.flat _ hM,
            plusRen_leafAddr _ h.flat _ hN, plusRen_transAddr _ _ hfp true _ hM, plusRen_transAddr _ _ hfp true _ hN]
      · have hNt : (N, true) ∈ Cat.letters := Cat.wl_listed _ _ (by rw [hw]; simp)
        have hMt : (Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) N, true) ∈ Cat.letters :=
          Cat.wl_listed _ _ (by rw [hnn]; simp)
        have hNf : (N, false) ∈ Cat.letters := Cat.letters_dual _ hNt
        have hMf : (Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) N, false) ∈ Cat.letters :=
          Cat.letters_dual _ hMt
        simp only [nodePlus, h.word p hb, hw, ← plusRen_flatAddr _ h.flat p hp]
        simp only [hin, hbank, hround, and_self, true_and, ↓reduceIte]
        simp only [Option.map_some, renameP, renamePort, plusRen_leafAddr _ h.flat _ hNt,
          plusRen_leafAddr _ h.flat _ hMt, plusRen_leafAddr _ h.flat _ hNf, plusRen_leafAddr _ h.flat _ hMf,
          plusRen_transAddr _ _ hfp false _ hMf, plusRen_transAddr _ _ hfp false _ hNf]
  | detached t w =>
      obtain ⟨more, rfl⟩ := h.more
      have hdet : K.detached t (ws ++ more) w = K.detached t ws w := hK t ws more w h.back hb
      simp only [nodePlus, hdet]
      cases hsrc : (K.detached t ws w).src with
      | nil => rfl
      | cons m rest =>
        cases rest with
        | cons m' rest' => rfl
        | nil =>
          simp only
          rw [occAt_ren Cat h.flat hL i 0 _ _ _ (wl_letters Cat m) (by
            intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> exact Cat.colourLetter_mem _ _)]
          cases occAt Cat ws leg i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
              [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] with
          | none => rfl
          | some incl =>
          simp only [Option.map_some, Option.bind_some]
          rw [occAt_ren Cat h.flat hL i 1 _ _ _ (by simp) (colour_letters Cat _ false)]
          cases occAt Cat ws leg i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] with
          | none => rfl
          | some one =>
          simp only [Option.map_some, Option.bind_some]
          rw [treeMap_ren h hL i (Cat.side m) t 2 hb]
          cases treeMap Cat ws leg i (Cat.side m) t 2 with
          | none => rfl
          | some tm =>
          simp only [Option.map_some, Option.bind_some]
          rw [occAt_ren Cat h.flat hL i tm.2 _ _ _ (by
            intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> exact Cat.colourLetter_mem _ _) (by simp)]
          cases occAt Cat ws leg i tm.2 (Cat.eqTwo (Cat.side m))
              [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] with
          | none => rfl
          | some two =>
          simp only [Option.map_some, Option.bind_some]
          cases hit : t.items with
          | none => rfl
          | some l =>
          have hl₀ := treeItems_inProgram t l hb hit
          have hl : ∀ it ∈ dualItems l, it.InProgram ws := by
            intro it hit'
            simp only [dualItems, List.mem_map, List.mem_reverse] at hit'
            obtain ⟨it₀, h₀, rfl⟩ := hit'
            have := hl₀ it₀ h₀
            cases it₀ with
            | node i b => exact this
            | wire a => trivial
          have ll := ports_low (Cat := Cat) (dualItems l) hl
          simp only [Option.map_some, renameP, ports_ren h (dualItems l) hl, colourPort_ren Cat h.flat,
            crossLeft_ren Cat h.flat _ false _ ll, idPorts_ren Cat h.flat _ ll, renamePort]

/-- **The expansion of a node reads the expansions and the items of the nodes it refers to only.** -/
theorem nodePlus_congr (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (legs legs' : ℕ → Option (List Item × List Item)) (env env' : ℕ → Option (CExpr P.R.signature)) (i : ℕ)
    (e : ENode) (hl : ∀ j ∈ e.refs, legs' j = legs j) (he : ∀ j ∈ e.refs, env' j = env j) :
    Cat.nodePlus ws leg K legs' env' i e = Cat.nodePlus ws leg K legs env i e := by
  cases e <;> simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl he <;>
    simp only [nodePlus, hl, he]

/-- **The expansions of the old nodes over an extended program are the old ones, renamed**, when the nodes are
appended to the expressions, refer backwards, have their program nodes on the old program, have their items on it,
keep their items, and are covered by the catalogue. -/
theorem plusFrom_ren (h : Cat.ProgExt ws ws') (hL : Cat.LegRen ws ws' leg leg') (K : RecordKit)
    (hK : K.DetachedLocal) (legs legs' : ℕ → Option (List Item × List Item)) (es new : List ENode)
    (hlg : ∀ j < es.length, legs' j = legs j)
    (hon : ∀ j < es.length, ∀ x, legs j = some x → ItemsOn ws x)
    (hback : ∀ (i : ℕ) (hi : i < es.length), ∀ c ∈ (es[i]).refs, c < i)
    (hb : ∀ e ∈ es, e.NodesBelow ws.length) (hc : ∀ e ∈ es, Cat.NodeCovered ws K e) :
    ∀ i < es.length, (Cat.plusFrom ws' leg' K legs' 0 [] (es ++ new)).getD i none =
      ((Cat.plusFrom ws leg K legs 0 [] es).getD i none).map (renameP σ) := by
  have e1 := plusFrom_eq Cat ws' leg' K legs' [] (es ++ new)
  have e2 := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e1 e2
  rw [e1, e2]
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [foldApp_getD_append _ _ _ _ hi, foldApp_getD _ _ _ hi, foldApp_getD _ _ _ hi]
    simp only [List.length_take, length_foldApp, Nat.min_eq_left hi.le]
    set legsM : ℕ → Option (List Item × List Item) := fun j => if j < es.length then legs j else none with hM
    have hr := hback i hi
    rw [nodePlus_congr ws' leg' K legs legs' _ _ i (es[i]) (fun j hj => hlg j (by have := hr j hj; omega)) (fun _ _ => rfl),
      nodePlus_congr ws' leg' K legsM legs _ _ i (es[i]) (fun j hj => by
        have := hr j hj; simp only [hM, if_pos (show j < es.length by omega)]) (fun _ _ => rfl),
      nodePlus_congr ws leg K legsM legs _ _ i (es[i]) (fun j hj => by
        have := hr j hj; simp only [hM, if_pos (show j < es.length by omega)]) (fun _ _ => rfl)]
    refine nodePlus_ren h hL K hK legsM (fun j x hx => ?_) _ _ (fun j => ?_) i (es[i])
      (hb _ (List.getElem_mem hi)) (hc _ (List.getElem_mem hi))
    · simp only [hM] at hx
      split at hx
      · exact hon j (by assumption) x hx
      · cases hx
    · rw [getD_take, getD_take]
      split
      · next hj => rw [← foldApp_getD_append _ es new j (by omega)]; exact ih j hj (by omega)
      · rfl

end PlusCatalogue

end SymPlGH.Paper.Section14Record
