module

public import SymPlGH.Paper.Section14PlusTextDiscKeys

/-!
# The keys of the variables as tokens (Lemma 14.36)

A key of a variable (`PlusVarKey`) written as a token of the compressed expressions (`CToken`), injectively
(`keyTok`, with the inverse `keyUntok`, `keyTok_injective`), so that the lists of keys of the expansion and of the disc of the root are printed by the
programs of lists of tokens. The variable of `D` read off a variable of `T` is then the index of its token in the list of
the tokens of the keys of `T` (`keyVarMap_eq_tok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct

/-- **The token of a key**: the kind and the further index in the first entry (`kind + 5 · index`), the node in the
second, the local tensor (or the port, with the side) and the leg in the last two. -/
def keyTok : PlusVarKey → CToken
  | .occ i j => (0, i, (j, false), (0, false))
  | .leg i j o t => (1 + 5 * t, i, (j, false), (o, false))
  | .trans i s m => (2, i, (m, s), (0, false))
  | .transport i => (3, i, (0, false), (0, false))
  | .rot i j none => (4, i, (j, false), (0, false))
  | .rot i j (some (o, t)) => (4 + 5 * t, i, (j, true), (o, false))

/-- **The key of a token**, inverse to `keyTok`. -/
def keyUntok (c : CToken) : PlusVarKey :=
  match c.1 % 5 with
  | 0 => .occ c.2.1 c.2.2.1.1
  | 1 => .leg c.2.1 c.2.2.1.1 c.2.2.2.1 (c.1 / 5)
  | 2 => .trans c.2.1 c.2.2.1.2 c.2.2.1.1
  | 3 => .transport c.2.1
  | _ => if c.2.2.1.2 then .rot c.2.1 c.2.2.1.1 (some (c.2.2.2.1, c.1 / 5)) else .rot c.2.1 c.2.2.1.1 none

theorem keyUntok_keyTok (k : PlusVarKey) : keyUntok (keyTok k) = k := by
  cases k with
  | occ i j => simp [keyTok, keyUntok]
  | leg i j o t =>
      have h1 : (1 + 5 * t) % 5 = 1 := by omega
      have h2 : (1 + 5 * t) / 5 = t := by omega
      simp [keyTok, keyUntok, h1, h2]
  | trans i s m => simp [keyTok, keyUntok]
  | transport i => simp [keyTok, keyUntok]
  | rot i j o =>
      rcases o with _ | ⟨o, t⟩
      · simp [keyTok, keyUntok]
      · have h1 : (4 + 5 * t) % 5 = 4 := by omega
        have h2 : (4 + 5 * t) / 5 = t := by omega
        simp [keyTok, keyUntok, h1, h2]

/-- **The token of a key determines the key.** -/
theorem keyTok_injective : Function.Injective keyTok := fun k k' h => by
  rw [← keyUntok_keyTok k, ← keyUntok_keyTok k', h]

/-- The index of a key in a list of keys is the index of its token in the list of their tokens. -/
theorem idxOf_keyTok (ks : List PlusVarKey) (k : PlusVarKey) : (ks.map keyTok).idxOf (keyTok k) = ks.idxOf k := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
      simp only [List.map_cons, List.idxOf_cons]
      by_cases h : a = k
      · subst h; simp
      · have h' : keyTok a ≠ keyTok k := fun e => h (keyTok_injective e)
        simp [beq_iff_eq, h, h', ih]

/-- A key lies in a list of keys exactly when its token lies in the list of their tokens. -/
theorem mem_keyTok (ks : List PlusVarKey) (k : PlusVarKey) : keyTok k ∈ ks.map keyTok ↔ k ∈ ks := by
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := List.mem_map.mp h
    rwa [keyTok_injective e] at ha
  · exact List.mem_map_of_mem

/-- **The variable of `T` with the token of the key of the variable `v` of `D`**, among `n` variables of `T`, read off
the lists of the tokens of the keys. -/
def tokVarIdx (tT tD : List CToken) (n v : ℕ) : Option ℕ :=
  match tD[v]? with
  | some k => if tT.idxOf k < n then some (tT.idxOf k) else none
  | none => none

/-- **The variable of `T` with the key of a variable of `D` is read off the tokens of the keys.** -/
theorem keyVarMap_eq_tok {psT psD : List ℕ} (keysT keysD : List PlusVarKey) (v : Fin psD.length) :
    (keyVarMap (psT := psT) keysT keysD v).map Fin.val =
      tokVarIdx (keysT.map keyTok) (keysD.map keyTok) psT.length v := by
  unfold keyVarMap tokVarIdx
  rw [List.getElem?_map]
  cases keysD[v.val]? with
  | none => rfl
  | some key =>
      simp only [Option.map_some, idxOf_keyTok]
      split_ifs <;> rfl

end SymPlGH.Paper.Section14Record
