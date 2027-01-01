module

public import SymPlGH.Paper.Section14PlusDiscReaderFixed
public import SymPlGH.Paper.Section14PlusDiscKeySlice
public import SymPlGH.Paper.Section14PlusDetachedSim
public import SymPlGH.Paper.Section14PlusRootSimFacts
public import SymPlGH.Paper.Section14PlusTextKeysNodup
public import SymPlGH.Paper.Section14PlusRotTextTLeaves
public import SymPlGH.Paper.Section14PlusPlaceCupInsert

/-!
# The readers of the variables of `D⁺` under the letter map, at a record (Section 14.10, Lemma 14.47)

At a record, with the keys of the expansion node by node (`Record.envTR`, those of `Record.textKeys`) and the keys of
the parts of the nodes of the family with seams (`Record.keyPartsAt`, those of `Record.discKeys'`), the invariant
`Record.ReaderInv` holds at every node (`Record.readerInv_run`) from:

* the steps of the nodes without readers of their own and of the fixed nodes, proved here from the expansions of the
  nodes (`PlusCatalogue.nodePlus`), the keys of the expansion (`nodeTextKeys`, with their number the number of the
  variables, `Record.envTR_count`) and the keys of the parts (`nodeDiscKeys`), the legs of the expansion and of the discs
  agreeing at every node other than a map of a rotated form (`runLeg_eq_discLeg_of_ne`);
* the passage of the seats from a node to its children (`SeatStepsRun`);
* the steps of the maps of rotated forms and of the detached trees.

At the root the invariant is `ReaderKeys` for the keys of the two texts (`Record.readerKeys_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

set_option quotPrecheck false
set_option hygiene false

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐫𝐓" => rotTextKeys Cat r.program (r.exprLegs K)

/-- **The keys of the expansion of the node `i`** (`textKeysFrom`, whose value at the root is `Record.textKeys`). -/
def Record.envTR (i : ℕ) : List PlusVarKey :=
  (textKeysFrom Cat r.program (rleg) K (𝐫𝐓) 0 [] r.exprs).getD i []

variable {Cat K r}

theorem Record.envTR_root : Record.envTR Cat K r r.rootNode = Record.textKeys Cat K (𝐫𝐓) r := rfl

/-- The keys of the expansion of a node are those of its kind, given the keys of the earlier nodes. -/
theorem Record.envTR_node {i : ℕ} (hi : i < r.exprs.length) :
    ∃ env : ℕ → List PlusVarKey, (∀ j < i, env j = Record.envTR Cat K r j) ∧
      Record.envTR Cat K r i = nodeTextKeys Cat r.program (rleg) K (𝐫𝐓) env i r.exprs[i] := by
  obtain ⟨-, -, hget⟩ := textKeysFrom_getD Cat r.program (rleg) K (𝐫𝐓) r.exprs 0 [] rfl
  obtain ⟨env, h1, h2⟩ := hget i hi
  simp only [Nat.zero_add] at h1 h2
  exact ⟨env, h1, h2⟩

/-- **The keys of the expansion of a node are as many as its variables.** -/
theorem Record.envTR_count {a : ℕ} {x : CExpr P.R.signature} (hx : r.plusAt Cat (rleg) K a = some x) :
    (Record.envTR Cat K r a).length = nVars x := by
  have hF := (transRel_plusFrom (Cat := Cat) (K := K) (r := r) (rleg) r.exprs 0 [] [] rfl
    ⟨rfl, fun j x hx => by simp at hx⟩).2 a x hx
  rw [nVars_eq_plusVarCount, plusVarCount_eq_length]
  exact hF.length_eq

theorem Record.xAt_of_plusAt {a : ℕ} {x : CExpr P.R.signature} (hx : r.plusAt Cat (rleg) K a = some x) :
    Record.xAt Cat K r a = x := by
  simp [Record.xAt, hx]

theorem legKeysAt_congr_reader {leg₁ leg₂ : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ}
    (h : ∀ o a, leg₁ i j o a = leg₂ i j o a) : ∀ (off : ℕ) (w : Word), legKeysAt leg₁ i j off w = legKeysAt leg₂ i j off w
  | _, [] => rfl
  | off, a :: rest => by simp only [legKeysAt, h off a, legKeysAt_congr_reader h (off + 1) rest]

theorem occKeys_congr_reader {leg₁ leg₂ : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ}
    (h : ∀ o a, leg₁ i j o a = leg₂ i j o a) (u v : Word) : occKeys leg₁ i j u v = occKeys leg₂ i j u v := by
  simp only [occKeys, legKeysAt_congr_reader h]

theorem BodyInsAt.plusVarCount {b B : Body Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ}
    (h : BodyInsAt (plusKinds Cat r.program) b B σ) :
    plusVarCount (flatten Cat r.program (B.term (plusKinds Cat r.program))) =
      plusVarCount (flatten Cat r.program (b.term (plusKinds Cat r.program))) := by
  induction h with
  | refl => rfl
  | cup n X _ _ _ _ ih => rw [Body.plusVarCount_insertCup, ih]

variable {cands : Bool → List Letter} {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)} {kT kD : List PlusVarKey}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}

local notation "𝐋" => Record.discLeg Cat K r
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD
local notation "𝐄" => (Record.letterEs' Cat K r 𝐋 cands ext r.rootNode 0).1
local notation "𝐑" => Record.ReaderInv Cat K r 𝐋 cands ext extMap U Δr kT kD (Record.envTR Cat K r) 𝐤𝐩
local notation "𝐒𝐕" => Record.ReaderSeatV Cat K r 𝐋 cands ext Δr kD 𝐤𝐩

variable (Cat K r cands ext Δr kD rotD) in
/-- **The passage of the seats from a node to its children**, for the nodes without readers of their own: a seat (or no
variables) of the node gives one of each child at its leaf. -/
structure SeatStepsRun : Prop where
  juxt : ∀ i o a b, r.exprs[i]? = some (.juxt a b) →
    (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐕 i o →
    𝐒𝐕 a (Record.childOff Cat K r i [Step.tens_l] o) ∧ 𝐒𝐕 b (Record.childOff Cat K r i [Step.tens_r] o)
  mtensor : ∀ i o a b, r.exprs[i]? = some (.mtensor a b) →
    (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐕 i o →
    𝐒𝐕 a (Record.childOff Cat K r i [Step.tens_l] o) ∧ 𝐒𝐕 b (Record.childOff Cat K r i [Step.tens_r] o)
  apply : ∀ i o m a, r.exprs[i]? = some (.apply m a) →
    (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐕 i o →
    𝐒𝐕 a (Record.childOff Cat K r i [Step.compL] o) ∧ 𝐒𝐕 m (Record.childOff Cat K r i [Step.compR] o)
  mcomp : ∀ i o a b, r.exprs[i]? = some (.mcomp a b) →
    (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐕 i o →
    𝐒𝐕 a (Record.childOff Cat K r i [Step.compL] o) ∧ 𝐒𝐕 b (Record.childOff Cat K r i [Step.compR] o)
  scalar : ∀ i o c a, r.exprs[i]? = some (.scalar c a) →
    (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐕 i o → 𝐒𝐕 a (Record.childOff Cat K r i [] o)
  placeCup : ∀ i o p a n, r.exprs[i]? = some (.placeCup p a n) →
    (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐕 i o →
    𝐒𝐕 a (Record.childOff Cat K r i [Step.compL] o)
  close : ∀ i o a n p, r.exprs[i]? = some (.close a n p) →
    (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐕 i o → 𝐒𝐕 a (Record.childOff Cat K r i [Step.compL] o)
  rotate : ∀ i o a k, r.exprs[i]? = some (.rotate a k) →
    (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐕 i o →
    𝐒𝐕 a (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
  bend : ∀ i o a k, r.exprs[i]? = some (.bend a k) →
    (∃ c, r.plusAt Cat (rleg) K i = some c) → 𝐒𝐕 i o →
    𝐒𝐕 a (Record.childOff Cat K r i [Step.compR, Step.tens_r] o)

theorem varKinds_identity' (q : ℕ × Bool) : CExpr.varKinds (CExpr.identity (S := P.R.signature) q) = [] := rfl

/-- The expansion of a node with none is an identity, without variables. -/
theorem Record.readerInv_of_plusAt_none {i o : ℕ} (hc : r.plusAt Cat (rleg) K i = none) : 𝐑 i o :=
  Record.readerInv_noVars (by simp [Record.xAt, hc, CExpr.varKinds])

set_option maxHeartbeats 4000000 in
/-- **The invariant at every node of a record**, from the passage of the seats to the children, the steps of the maps of
rotated forms and of the detached trees, and the numbers of the variables of the parts against their keys. -/
theorem Record.readerInv_run {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hrot : RotDiscLeavesOK' Cat K cands r rotD)
    (hseat : SeatStepsRun Cat K r cands ext Δr kD rotD)
    (hrotMap : ∀ i o tR tL j k, r.exprs[i]? = some (.rotMap tR tL j k) → (∀ a, a < i → ∀ o', 𝐑 a o') → 𝐑 i o)
    (hdetached : ∀ i o t w, r.exprs[i]? = some (.detached t w) → (∀ a, a < i → ∀ o', 𝐑 a o') → 𝐑 i o) :
    ∀ i o, 𝐑 i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  by_cases hi : i < r.exprs.length
  swap
  · exact Record.readerInv_of_none (partsAt'_of_ge Cat 𝐋 cands K r (Nat.le_of_not_lt hi))
  have he : r.exprs[i]? = some r.exprs[i] := List.getElem?_eq_getElem hi
  obtain ⟨env, henv, hkey⟩ := Record.envTR_node (Cat := Cat) (K := K) (r := r) hi
  cases hc : r.plusAt Cat (rleg) K i with
  | none => exact Record.readerInv_of_plusAt_none hc
  | some c =>
  have hxi : Record.xAt Cat K r i = c := Record.xAt_of_plusAt hc
  have hpl := hc
  rw [plusAt_eq _ _ _ _ _ hi] at hpl
  -- children read off the environment of the earlier nodes
  have hch : ∀ {a : ℕ} {x : CExpr P.R.signature},
      (if a < i then r.plusAt Cat (rleg) K a else none) = some x →
        a < i ∧ r.plusAt Cat (rleg) K a = some x ∧ Record.xAt Cat K r a = x := by
    intro a x h
    by_cases ha : a < i
    · simp only [ha, ite_true] at h; exact ⟨ha, h, Record.xAt_of_plusAt h⟩
    · simp [ha] at h
  cases hE : r.exprs[i] with
  | fixed t s g =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus] at hpl
      have hne : ∀ tR tL j k, ENode.fixed t s g ≠ .rotMap tR tL j k := by intro _ _ _ _ h; cases h
      have hleg : ∀ j o a, (rleg) i j o a = 𝐋 i j o a := runLeg_eq_discLeg_of_ne he hne
      have hocc : Cat.occSelAt r.program 𝐋 i 0 (Cat.fixed t (legWord r.program s) (legWord r.program g))
          (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)) = some c := by
        rw [← hpl]; unfold PlusCatalogue.occSelAt; exact (occAt_congr_leg Cat r.program i hleg 0 _ _ _).symm
      refine Record.readerInv_fixedShape (U' := Cat.flatW (legWord r.program s)) (V' := Cat.flatW (legWord r.program g))
        hext hap ?_ ?_ ?_ ?_ ?_ ?_
      · rw [partsAt'_eq_env Cat 𝐋 cands K r i hi, hE, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ hne]
        simp only [nodeParts, hocc, hxi]
      · rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
        simp [hE]
      · rw [hxi]; exact Record.envTR_count hc
      · have hk := Record.keyPartsAt_eq (Cat := Cat) (K := K) (cands := cands) (r := r) (rotD := rotD) he
        simp only [nodeDiscKeys] at hk
        rw [hk, hkey]
        simp [nodeTextKeys, occKeys_congr_reader (fun o a => hleg 0 o a)]
      · intro Pth F σ E' hl
        exact Record.plusVarCount_dLink hrot hl
      · intro Pth Bimg Bpost σ E' hl
        obtain ⟨b, hb, -, hh, -⟩ := hl
        rw [nVars_eq_plusVarCount, BodyInsAt.plusVarCount hh.toAt]
        exact Record.plusVarCount_body hrot hb
  | fixedMap t s g =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus] at hpl
      have hne : ∀ tR tL j k, ENode.fixedMap t s g ≠ .rotMap tR tL j k := by intro _ _ _ _ h; cases h
      have hleg : ∀ j o a, (rleg) i j o a = 𝐋 i j o a := runLeg_eq_discLeg_of_ne he hne
      have hocc : Cat.occSelAt r.program 𝐋 i 0 (Cat.fixed t (legWord r.program s) (legWord r.program g))
          (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)) = some c := by
        rw [← hpl]; unfold PlusCatalogue.occSelAt; exact (occAt_congr_leg Cat r.program i hleg 0 _ _ _).symm
      refine Record.readerInv_fixedShape (U' := Cat.flatW (legWord r.program s)) (V' := Cat.flatW (legWord r.program g))
        hext hap ?_ ?_ ?_ ?_ ?_ ?_
      · rw [partsAt'_eq_env Cat 𝐋 cands K r i hi, hE, nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ hne]
        simp only [nodeParts, hocc, hxi]
      · rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
        simp [hE]
      · rw [hxi]; exact Record.envTR_count hc
      · have hk := Record.keyPartsAt_eq (Cat := Cat) (K := K) (cands := cands) (r := r) (rotD := rotD) he
        simp only [nodeDiscKeys] at hk
        rw [hk, hkey]
        simp [nodeTextKeys, occKeys_congr_reader (fun o a => hleg 0 o a)]
      · intro Pth F σ E' hl
        exact Record.plusVarCount_dLink hrot hl
      · intro Pth Bimg Bpost σ E' hl
        obtain ⟨b, hb, -, hh, -⟩ := hl
        rw [nVars_eq_plusVarCount, BodyInsAt.plusVarCount hh.toAt]
        exact Record.plusVarCount_body hrot hb
  | cup p =>
      rw [hE] at hpl
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hpl
      exact Record.readerInv_noVars (by rw [hxi, ← hpl]; rfl)
  | ident p =>
      rw [hE] at hpl
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hpl
      exact Record.readerInv_noVars (by rw [hxi, ← hpl]; rfl)
  | juxt a b =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
      obtain ⟨x, hx, y, hy, rfl⟩ := hpl
      obtain ⟨ha, hxa, hxa'⟩ := hch hx
      obtain ⟨hb, -, hxb'⟩ := hch hy
      have hsh : Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b) := by
        rw [hxi, hxa', hxb']
      refine Record.readerInv_two (Or.inr hsh) (by rw [hkey]; simp [nodeTextKeys, henv a ha, henv b hb])
        (by rw [hxa']; exact Record.envTR_count hxa) (ih a ha o) (ih b hb _) fun hs => ?_
      have := hseat.juxt i o a b he ⟨_, hc⟩ hs
      simpa [Record.childOff, hsh, compressedBase] using this
  | mtensor a b =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
      obtain ⟨x, hx, y, hy, rfl⟩ := hpl
      obtain ⟨ha, hxa, hxa'⟩ := hch hx
      obtain ⟨hb, -, hxb'⟩ := hch hy
      have hsh : Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b) := by
        rw [hxi, hxa', hxb']
      refine Record.readerInv_two (Or.inr hsh) (by rw [hkey]; simp [nodeTextKeys, henv a ha, henv b hb])
        (by rw [hxa']; exact Record.envTR_count hxa) (ih a ha o) (ih b hb _) fun hs => ?_
      have := hseat.mtensor i o a b he ⟨_, hc⟩ hs
      simpa [Record.childOff, hsh, compressedBase] using this
  | apply m a =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
      obtain ⟨x, hx, y, hy, rfl⟩ := hpl
      obtain ⟨ha, hxa, hxa'⟩ := hch hx
      obtain ⟨hm, -, hxm'⟩ := hch hy
      have hsh : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r m) := by
        rw [hxi, hxa', hxm']
      refine Record.readerInv_two (Or.inl hsh) (by rw [hkey]; simp [nodeTextKeys, henv a ha, henv m hm])
        (by rw [hxa']; exact Record.envTR_count hxa) (ih a ha o) (ih m hm _) fun hs => ?_
      have := hseat.apply i o m a he ⟨_, hc⟩ hs
      simpa [Record.childOff, hsh, compressedBase] using this
  | mcomp a b =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
      obtain ⟨x, hx, y, hy, rfl⟩ := hpl
      obtain ⟨ha, hxa, hxa'⟩ := hch hx
      obtain ⟨hb, -, hxb'⟩ := hch hy
      have hsh : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r b) := by
        rw [hxi, hxa', hxb']
      refine Record.readerInv_two (Or.inl hsh) (by rw [hkey]; simp [nodeTextKeys, henv a ha, henv b hb])
        (by rw [hxa']; exact Record.envTR_count hxa) (ih a ha o) (ih b hb _) fun hs => ?_
      have := hseat.mcomp i o a b he ⟨_, hc⟩ hs
      simpa [Record.childOff, hsh, compressedBase] using this
  | scalar c' a =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus] at hpl
      obtain ⟨ha, -, hxa'⟩ := hch hpl
      have hsh : Record.xAt Cat K r i = Record.xAt Cat K r a := by rw [hxi, hxa']
      refine Record.readerInv_same hsh (by rw [hkey]; simp [nodeTextKeys, henv a ha]) (ih a ha o) fun hs => ?_
      have := hseat.scalar i o c' a he ⟨_, hc⟩ hs
      simpa [Record.childOff, compressedBase] using this
  | placeCup p a n =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := hpl
      obtain ⟨ha, -, hxa'⟩ := hch hx
      have hsh : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (.tensor (Cat.idPorts r.program (Cat.ports r.program cc.1))
          (.tensor (.cup (Cat.flatAddr r.program p, false)) (Cat.idPorts r.program (Cat.ports r.program cc.2)))) := by
        rw [hxi, hxa']
      refine Record.readerInv_compFree hsh (by simp [CExpr.varKinds]) (by rw [hkey]; simp [nodeTextKeys, henv a ha])
        (ih a ha o) fun hs => ?_
      have := hseat.placeCup i o p a n he ⟨_, hc⟩ hs
      simpa [Record.childOff, hsh, compressedBase] using this
  | close a n p =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
      obtain ⟨x, hx, la, -, cc, -, dd, -, rfl⟩ := hpl
      obtain ⟨ha, -, hxa'⟩ := hch hx
      have hsh : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (.tensor (Cat.idPorts r.program (Cat.ports r.program cc.1))
          (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program dd.2)))) := by
        rw [hxi, hxa']
      refine Record.readerInv_compFree hsh (by simp [CExpr.varKinds]) (by rw [hkey]; simp [nodeTextKeys, henv a ha])
        (ih a ha o) fun hs => ?_
      have := hseat.close i o a n p he ⟨_, hc⟩ hs
      simpa [Record.childOff, hsh, compressedBase] using this
  | rotate a k =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := hpl
      obtain ⟨ha, -, hxa'⟩ := hch hx
      refine Record.readerInv_rotateShape (a := a) (by rw [hxi, hxa']) (by simp) (by simp) (by simp)
        (by simp [CExpr.varKinds]) (by rw [hkey]; simp [nodeTextKeys, henv a ha]) (ih a ha _) fun hs => ?_
      have := hseat.rotate i o a k he ⟨_, hc⟩ hs
      rw [show Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o =
        o + (leafCount (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cc.1))) +
          leafCount (Cat.idPorts r.program (dualPorts (Cat.ports r.program cc.1)))) by
        simp [Record.childOff, hxi, hxa', compressedBase, Nat.add_assoc]] at this
      exact this
  | bend a k =>
      rw [hE] at hpl he hkey
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpl
      obtain ⟨x, hx, la, -, cc, -, rfl⟩ := hpl
      obtain ⟨ha, -, hxa'⟩ := hch hx
      refine Record.readerInv_bendShape (a := a) (by rw [hxi, hxa']) (by simp [CExpr.varKinds]) (by simp)
        (by rw [hkey]; simp [nodeTextKeys, henv a ha]) (ih a ha _) fun hs => ?_
      have := hseat.bend i o a k he ⟨_, hc⟩ hs
      rw [show Record.childOff Cat K r i [Step.compR, Step.tens_r] o =
        o + (leafCount (CExpr.tensor (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cc.1)))
            (Cat.idPorts r.program (Cat.ports r.program cc.2))) +
          leafCount (Cat.idPorts r.program (dualPorts (Cat.ports r.program cc.1)))) by
        simp [Record.childOff, hxi, hxa', compressedBase, Nat.add_assoc]] at this
      exact this
  | rotMap tR tL j k => exact hrotMap i o tR tL j k (hE ▸ he) ih
  | detached t w => exact hdetached i o t w (hE ▸ he) ih
  | transport p w inv =>
      refine Record.readerInv_of_none ?_
      rw [partsAt'_eq_env Cat 𝐋 cands K r i hi, hE,
        nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      rfl

/-- **The readers of `D⁺` go to readers of the disc of the root with the same keys** (`ReaderKeys`, the input of
`hvar_of_readerKeys`), at a record with the disc `Δr` of its root, from the invariant at every node. -/
theorem Record.readerKeys_run {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hrot : RotDiscLeavesOK' Cat K cands r rotD)
    (hseat : SeatStepsRun Cat K r cands ext Δr (Record.discKeys' Cat K cands r rotD r.rootNode) rotD)
    (hrotMap : ∀ i o tR tL j k, r.exprs[i]? = some (.rotMap tR tL j k) →
      (∀ a, a < i → ∀ o', Record.ReaderInv Cat K r 𝐋 cands ext extMap U Δr (Record.textKeys Cat K (𝐫𝐓) r)
        (Record.discKeys' Cat K cands r rotD r.rootNode) (Record.envTR Cat K r) 𝐤𝐩 a o') →
      Record.ReaderInv Cat K r 𝐋 cands ext extMap U Δr (Record.textKeys Cat K (𝐫𝐓) r)
        (Record.discKeys' Cat K cands r rotD r.rootNode) (Record.envTR Cat K r) 𝐤𝐩 i o)
    (hdetached : ∀ i o t w, r.exprs[i]? = some (.detached t w) →
      (∀ a, a < i → ∀ o', Record.ReaderInv Cat K r 𝐋 cands ext extMap U Δr (Record.textKeys Cat K (𝐫𝐓) r)
        (Record.discKeys' Cat K cands r rotD r.rootNode) (Record.envTR Cat K r) 𝐤𝐩 a o') →
      Record.ReaderInv Cat K r 𝐋 cands ext extMap U Δr (Record.textKeys Cat K (𝐫𝐓) r)
        (Record.discKeys' Cat K cands r rotD r.rootNode) (Record.envTR Cat K r) 𝐤𝐩 i o)
    (hΔ : (Record.partsAt' Cat 𝐋 cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r) :
    ReaderKeys (Record.textKeys Cat K (𝐫𝐓) r) (Record.discKeys' Cat K cands r rotD r.rootNode) (Record.plusD Cat K r)
      (flatten Cat r.program (Δr.term (𝐊))) (Record.letterMapD' Cat K r 𝐋 cands ext extMap
        (flatten Cat r.program (Δr.term (𝐊)))) U :=
  Record.readerKeys_of_readerInv hΔ hx Record.envTR_root (Record.discKeys'_eq_keyPartsAt r.rootNode).symm
    (Record.readerInv_run hext hap hrot hseat hrotMap hdetached r.rootNode 0).1

end SymPlGH.Paper.Section14Record
