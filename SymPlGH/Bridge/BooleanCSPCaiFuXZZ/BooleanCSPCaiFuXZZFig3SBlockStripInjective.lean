module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockStripGeometry

/-!
# Distinct vertices in the all-length XZZ strip

The recursive four-terminal chain separates old vertices from newly
appended Fig. 3 vertices by height. This is the vertex portion of the
straight-line certificate for every capped block length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.IntegerStraightDrawing

private def xzzFig3MainSuccVertexEquiv (n : ℕ) :
    ((Bool × Fin 2) ⊕ XZZFig3MainInternal (n + 1)) ≃
      (((Bool × Fin 2) ⊕ XZZFig3MainInternal n) ⊕ (Fin 2 ⊕ Fin 10)) where
  toFun
    | .inl (false, port) => .inl (.inl (false, port))
    | .inl (true, port) => .inr (.inl port)
    | .inr (.inl port) => .inl (.inl (true, port))
    | .inr (.inr (.inl old)) => .inl (.inr old)
    | .inr (.inr (.inr new)) => .inr (.inr new)
  invFun
    | .inl (.inl (false, port)) => .inl (false, port)
    | .inl (.inl (true, port)) => .inr (.inl port)
    | .inl (.inr old) => .inr (.inr (.inl old))
    | .inr (.inl port) => .inl (true, port)
    | .inr (.inr new) => .inr (.inr (.inr new))
  left_inv := by
    intro v
    rcases v with ⟨side, port⟩ | inner
    · cases side <;> rfl
    · rcases inner with port | device
      · rfl
      · rcases device with old | new <;> rfl
  right_inv := by
    intro v
    rcases v with (⟨⟨side, port⟩ | old⟩) | (port | new)
    · cases side <;> rfl
    · rfl
    · rfl
    · rfl

private def xzzFig3MainSuccNewPoint (n : ℕ) : Fin 2 ⊕ Fin 10 → Point
  | .inl port => xzzFig3ShiftUp (6 * (n + 1))
      (xzzFig3SwappedStripPoint (.inl (true, port)))
  | .inr new => xzzFig3ShiftUp (6 * (n + 1))
      (xzzFig3SwappedStripPoint (.inr new))

private theorem xzzFig3MainSuccPoint_split (n : ℕ)
    (v : (Bool × Fin 2) ⊕ XZZFig3MainInternal (n + 1)) :
    xzzFig3MainStripPoint (n + 1) v =
      Sum.elim (xzzFig3MainStripPoint n) (xzzFig3MainSuccNewPoint n)
        (xzzFig3MainSuccVertexEquiv n v) := by
  rcases v with ⟨side, port⟩ | inner
  · cases side <;> rfl
  · rcases inner with port | device
    · rfl
    · rcases device with old | new <;> rfl

private theorem xzzFig3SwappedStripPoint_injective :
    Function.Injective xzzFig3SwappedStripPoint := by
  decide +kernel

private theorem xzzFig3ShiftUp_injective (height : ℤ) :
    Function.Injective (xzzFig3ShiftUp height) := by
  intro a b h
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, byy⟩
  simp only [xzzFig3ShiftUp, Prod.mk.injEq] at h
  apply Prod.ext
  · exact h.1
  · omega

private def xzzFig3MainSuccNewToSwapped :
    Fin 2 ⊕ Fin 10 → (Bool × Fin 2) ⊕ Fin 10
  | .inl port => .inl (true, port)
  | .inr new => .inr new

private theorem xzzFig3MainSuccNewToSwapped_injective :
    Function.Injective xzzFig3MainSuccNewToSwapped := by
  intro u v h
  cases u with
  | inl port =>
      cases v with
      | inl port' =>
          simpa [xzzFig3MainSuccNewToSwapped] using h
      | inr new =>
          simp [xzzFig3MainSuccNewToSwapped] at h
  | inr new =>
      cases v with
      | inl port =>
          simp [xzzFig3MainSuccNewToSwapped] at h
      | inr new' =>
          simpa [xzzFig3MainSuccNewToSwapped] using h

private theorem xzzFig3MainSuccNewPoint_eq (n : ℕ)
    (u : Fin 2 ⊕ Fin 10) :
    xzzFig3MainSuccNewPoint n u =
      xzzFig3ShiftUp (6 * (n + 1))
        (xzzFig3SwappedStripPoint (xzzFig3MainSuccNewToSwapped u)) := by
  cases u <;> rfl

private theorem xzzFig3MainSuccNewPoint_injective (n : ℕ) :
    Function.Injective (xzzFig3MainSuccNewPoint n) := by
  intro u v h
  rw [xzzFig3MainSuccNewPoint_eq,
    xzzFig3MainSuccNewPoint_eq] at h
  change xzzFig3ShiftUp (6 * (n + 1))
      (xzzFig3SwappedStripPoint (xzzFig3MainSuccNewToSwapped u)) =
    xzzFig3ShiftUp (6 * (n + 1))
      (xzzFig3SwappedStripPoint (xzzFig3MainSuccNewToSwapped v)) at h
  exact xzzFig3MainSuccNewToSwapped_injective
    (xzzFig3SwappedStripPoint_injective
      (xzzFig3ShiftUp_injective _ h))

private theorem xzzFig3MainSuccNewPoint_height_gt (n : ℕ)
    (u : Fin 2 ⊕ Fin 10) :
    8 + 6 * (n : ℤ) < (xzzFig3MainSuccNewPoint n u).2 := by
  cases u with
  | inl port =>
      have hp := (xzzFig3MainStripPoint_corners 0 port).2
      change xzzFig3SwappedStripPoint (.inl (true, port)) =
        (if port = 0 then 3 else -3, 8) at hp
      simp only [xzzFig3MainSuccNewPoint, hp,
        xzzFig3ShiftUp]
      omega
  | inr new =>
      have hbase : 2 < (xzzFig3SwappedStripPoint (.inr new)).2 := by
        fin_cases new <;> decide +kernel
      simp only [xzzFig3MainSuccNewPoint,
        xzzFig3ShiftUp] at *
      omega

/-- The recursively stacked four-terminal chain has no coincident
vertices at any length. Old and new vertices occupy disjoint height
intervals, while each translated Fig. 3 copy remains injective. -/
theorem xzzFig3MainStripPoint_injective (n : ℕ) :
    Function.Injective (xzzFig3MainStripPoint n) := by
  induction n with
  | zero =>
      exact xzzFig3SwappedStripPoint_injective
  | succ n ih =>
      have hsum : Function.Injective
          (Sum.elim (xzzFig3MainStripPoint n)
            (xzzFig3MainSuccNewPoint n)) := by
        apply Sum.elim_injective.mpr
        refine ⟨ih, xzzFig3MainSuccNewPoint_injective n, ?_⟩
        intro old new heq
        have hold := (xzzFig3MainStripPoint_bounds n old).2.2.2
        have hnew := xzzFig3MainSuccNewPoint_height_gt n new
        have hy := congrArg Prod.snd heq
        omega
      intro u v heq
      apply (xzzFig3MainSuccVertexEquiv n).injective
      apply hsum
      simpa only [xzzFig3MainSuccPoint_split] using heq

/-- The capped strip has distinct integer points for every block
length. The two terminals use x = ±6, cap hubs use x = ±5, and all
main-chain vertices remain in the central strip |x| ≤ 3. -/
theorem xzzFig3SBlockStripPoint_injective (n : ℕ) :
    Function.Injective (xzzFig3SBlockStripPoint n) := by
  let terminal : Bool → Point :=
    fun side => if side then (-6, 0) else (6, 0)
  let hub : Bool → Point :=
    fun side => if side then (-5, 5 + 3 * n) else (5, 5 + 3 * n)
  let main := xzzFig3MainStripPoint n
  have hterminal : Function.Injective terminal := by
    intro a b h
    cases a <;> cases b <;> simp [terminal] at h ⊢
  have hhub : Function.Injective hub := by
    intro a b h
    cases a <;> cases b <;> simp [hub] at h ⊢
  have hmainhub : ∀ old side, main old ≠ hub side := by
    intro old side h
    have hb := (xzzFig3MainStripPoint_bounds n old).1
    have hb' := (xzzFig3MainStripPoint_bounds n old).2.1
    have hx := congrArg Prod.fst h
    cases side <;> simp [hub, main] at hx <;> omega
  have hinternal : Function.Injective (Sum.elim main hub) :=
    Sum.elim_injective.mpr
      ⟨xzzFig3MainStripPoint_injective n, hhub, hmainhub⟩
  have htermInternal : ∀ side inner,
      terminal side ≠ Sum.elim main hub inner := by
    intro side inner h
    have hx := congrArg Prod.fst h
    cases side <;> cases inner with
    | inl old =>
        have hb := (xzzFig3MainStripPoint_bounds n old).1
        have hb' := (xzzFig3MainStripPoint_bounds n old).2.1
        simp [terminal, main] at hx
        omega
    | inr cap =>
        cases cap <;> simp [terminal, hub] at hx
  have heq : xzzFig3SBlockStripPoint n =
      Sum.elim terminal (Sum.elim main hub) := by
    funext v
    cases v with
    | inl side => cases side <;> rfl
    | inr inner =>
        cases inner with
        | inl old => rfl
        | inr side => cases side <;> rfl
  rw [heq]
  exact Sum.elim_injective.mpr ⟨hterminal, hinternal, htermInternal⟩

/-- Every drawn edge has two distinct endpoints at every length. The
literal bipartition excludes loops, and the strip coordinates preserve
distinct vertices. -/
theorem xzzFig3SBlockStripPoint_nondegenerate (n : ℕ) :
    ∀ edge,
      xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src edge) ≠
        xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst edge) := by
  intro edge h
  have hv := xzzFig3SBlockStripPoint_injective n h
  exact (xzzFig3SBlockBipartition n).proper edge
    (congrArg (xzzFig3SBlockBipartition n).side hv)

end SymPlGH.Bridge
