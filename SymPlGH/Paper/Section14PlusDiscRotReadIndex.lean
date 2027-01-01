module

public import SymPlGH.Paper.Section14PlusDiscRotReadSeat

/-!
# The positions of the readers of the inclusions in the keys of the disc with the seams (Section 14.10, Lemma 14.47)

At the legs of the discs, the inclusion of a side or of a seam is a local tensor with the reader of the wire of its
source on its first leg and identities on the others, and its adjoint a local tensor with identities on all legs
(`SidePieceShape`). So the inclusion has two variables (the reader, then the local tensor) and the adjoint one. Counted
in the variables of the disc of the map of a rotated form with the seams, the reader at the source of the inclusion of
the side `s` (port `0`) and at the inclusion of the seam `m` of the side `s` stand where the keys `rotDiscKeysS` list
`.trans i s 0` and `.trans i s m`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

variable (Cat K r) in
/-- **The shape of a side at the legs of the discs**, the inclusion at the counter `ji` and the adjoint at `ja` of the
node `i`: the inclusion a local tensor from a single letter with its legs, the adjoint a local tensor with its legs. -/
def SidePieceShape (i ji ja : ℕ) : Option (RotSide P) → Prop
  | none => True
  | some sp => (∃ kI b₀ v, sp.incl.src = [b₀] ∧
      sp.incl.expr = Cat.wrapOcc r.program (Record.discLeg Cat K r i ji) kI [b₀] v) ∧
    ∃ kA u v, sp.adj.expr = Cat.wrapOcc r.program (Record.discLeg Cat K r i ja) kA u v

/-- **A side given by its specification has its shape.** -/
theorem sidePieceShape_of_spec {i ji ja : ℕ} {Yf uS uT : Word} :
    ∀ {o : Option (RotSide P)}, SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT o →
      SidePieceShape Cat K r i ji ja o
  | none, _ => trivial
  | some sp, h => by
      obtain ⟨a, b, N, x, y, -, -, -, -, ha, -, -, -, hx, hy, rfl⟩ := h
      obtain ⟨kx, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨ky, -, rfl⟩ := Option.map_eq_some_iff.mp hy
      rw [ha]
      exact ⟨⟨kx, _, _, rfl, rfl⟩, ⟨ky, _, _, rfl⟩⟩

/-- **A seam of a side has the shape of the side.** -/
theorem sidePieceShape_of_seamSide {cands : Bool → List Letter} {i ji ja m : ℕ} {D : List (ℕ × Bool)}
    {o : Option (RotSide P)} {x : Option (RotSide P)}
    (h : seamSide Cat r.program (Record.discLeg Cat K r) cands i ji ja m D o = some x) :
    SidePieceShape Cat K r i ji ja x ∧ (x.isSome = o.isSome) := by
  cases o with
  | none =>
      simp only [seamSide, Option.some.injEq] at h
      subst h
      exact ⟨trivial, rfl⟩
  | some sp =>
      simp only [seamSide, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      unfold seamAt at hp
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
      obtain ⟨c, hc, a, ha, e, he, rfl⟩ := hp
      obtain ⟨kA, -, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨kI, -, rfl⟩ := Option.map_eq_some_iff.mp he
      have hcw := (seamWire_spec Cat hc).1.1
      refine ⟨⟨⟨kI, _, _, hcw, by rw [hcw]⟩, ⟨kA, _, _, rfl⟩⟩, rfl⟩

section Shapes

variable {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
include hi

theorem SidePieceShape.incl_len {ji ja : ℕ} (hji : ji < 2) :
    ∀ {o : Option (RotSide P)}, SidePieceShape Cat K r i ji ja o →
      (sideLeaves true o).length = if o.isSome then 2 else 0
  | none, _ => rfl
  | some sp, ⟨⟨kI, b₀, v, _, he⟩, _⟩ => by
      simp [sideLeaves, he, leaves_wrapOcc_incl hi hji]

theorem SidePieceShape.adj_len {ji ja : ℕ} (hja : 2 ≤ ja) :
    ∀ {o : Option (RotSide P)}, SidePieceShape Cat K r i ji ja o →
      (sideLeaves false o).length = if o.isSome then 1 else 0
  | none, _ => rfl
  | some sp, ⟨_, ⟨kA, u, v, he⟩⟩ => by
      simp [sideLeaves, he, leaves_wrapOcc_adj hi hja]

theorem SidePieceShape.inclKeys {ji ja : ℕ} (hji : ji < 2) (s : Bool) {nports : ℕ} (hn : 0 < nports) :
    ∀ {o : Option (RotSide P)}, SidePieceShape Cat K r i ji ja o →
      rotSideInclKeys (Record.discLeg Cat K r) i ji s nports o =
        if o.isSome then [.trans i s 0, .rot i ji none] else []
  | none, _ => rfl
  | some sp, ⟨⟨kI, b₀, v, hs, _⟩, _⟩ => by
      simp only [rotSideInclKeys, hs, Option.isSome_some, ↓reduceIte]
      rw [rotOccKeys_incl hi hji]
      simp [rotInclKey, hn, hji]

theorem SidePieceShape.adjKeys_len {ji ja : ℕ} (hja : 2 ≤ ja) :
    ∀ {o : Option (RotSide P)}, SidePieceShape Cat K r i ji ja o →
      (rotSideAdjKeys (Record.discLeg Cat K r) i ja o).length = if o.isSome then 1 else 0
  | none, _ => rfl
  | some sp, _ => by
      simp only [rotSideAdjKeys, Option.isSome_some, ↓reduceIte]
      rw [rotOccKeys_adj hi hja]
      rfl

end Shapes

/-! ## Blocks of equal length -/

theorem flatMap_getElem?_block {α β : Type} (f : α → List β) (c : ℕ) :
    ∀ (l : List α) (k r : ℕ), (∀ a ∈ l, (f a).length = c) → r < c → ∀ a, l[k]? = some a →
      (l.flatMap f)[k * c + r]? = (f a)[r]?
  | [], k, r, _, _, a, h => by simp at h
  | b :: l, 0, r, hc, hr, a, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by rw [hc b (by simp)]; exact hr)]
  | b :: l, k + 1, r, hc, hr, a, h => by
      simp only [List.getElem?_cons_succ] at h
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hc b (by simp)]; nlinarith),
        hc b (by simp), show (k + 1) * c + r - c = k * c + r by rw [Nat.add_mul, Nat.one_mul]; omega]
      exact flatMap_getElem?_block f c l k r (fun a ha => hc a (by simp [ha])) hr a h

theorem length_flatMap_block {α β : Type} (f : α → List β) (c : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | b :: l, hc => by
      rw [List.flatMap_cons, List.length_append, hc b (by simp),
        length_flatMap_block f c l (fun a ha => hc a (by simp [ha]))]
      simp [Nat.add_mul, Nat.add_comm]

theorem getElem?_range_succ_map {n m : ℕ} (h1 : 1 ≤ m) (h2 : m < n) :
    ((List.range (n - 1)).map (· + 1))[m - 1]? = some m := by
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some]
  congr 1
  omega

/-! ## The keys of the disc of a map of a rotated form with the seams -/

/-- **The keys of the seams of the two sides at the port `m`**: the left side, then the right side. -/
def seamBlock (i : ℕ) (hasR hasL : Bool) (m : ℕ) : List PlusVarKey :=
  (if hasL then seamKeys i false m (seamCtrA false m) (seamCtrI false m) else []) ++
    (if hasR then seamKeys i true m (seamCtrA true m) (seamCtrI true m) else [])

theorem seamBlock_length (i : ℕ) (hasR hasL : Bool) (m : ℕ) :
    (seamBlock i hasR hasL m).length = (if hasL then 3 else 0) + (if hasR then 3 else 0) := by
  cases hasL <;> cases hasR <;> simp [seamBlock, seamKeys]

theorem seamKeys_flat (n : ℕ) (hasR hasL : Bool) (i : ℕ) :
    (seamOrder n hasR hasL).flatMap (fun sm => seamKeys i sm.1 sm.2 (seamCtrA sm.1 sm.2) (seamCtrI sm.1 sm.2)) =
      ((List.range (n - 1)).map (· + 1)).flatMap (seamBlock i hasR hasL) := by
  rw [seamOrder_keysS]
  rfl

/-- **The key of the reader of a seam**: at the seam `m` (`1 ≤ m < n`), the reader of the left side is the second key
of its block, that of the right side the second key after the keys of the left side. -/
theorem seamKeys_getElem_trans (n : ℕ) (hasR hasL : Bool) (i : ℕ) {m : ℕ} (h1 : 1 ≤ m) (h2 : m < n) (s : Bool)
    (hs : (if s then hasR else hasL) = true) :
    ((seamOrder n hasR hasL).flatMap (fun sm => seamKeys i sm.1 sm.2 (seamCtrA sm.1 sm.2) (seamCtrI sm.1 sm.2)))[
      (m - 1) * ((if hasL then 3 else 0) + (if hasR then 3 else 0)) +
        (if s then (if hasL then 3 else 0) + 1 else 1)]? = some (.trans i s m) := by
  rw [seamKeys_flat, flatMap_getElem?_block (seamBlock i hasR hasL) _ _ (m - 1) _
    (fun a _ => seamBlock_length i hasR hasL a) ?_ m (getElem?_range_succ_map h1 h2)]
  · cases s <;> cases hasL <;> cases hasR <;> simp_all [seamBlock, seamKeys]
  · cases s <;> cases hasL <;> cases hasR <;> simp_all

end SymPlGH.Paper.Section14Record
