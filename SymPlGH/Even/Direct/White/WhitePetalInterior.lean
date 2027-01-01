module

public import SymPlGH.Even.Direct.White.WhitePetalPlanar

/-!
# The interior of the petal and the fold as one step

See Lemma 14.11. The input of the fold is the interior of the petal in the
structural form `ψ' = L ω_N` of Lemma 14.11: nodes `O` whose only outer ribbons are the loop ribbon
`u` and the ribbon `r`
of the gathered vacuum, natural as a map from `r` to `u` for the passage of the strand of the hub, and a disk on `u`,
`r` (`ReplayTable.PetalInterior`). With no vacuum of the strand of the hub the interior has the one outer ribbon `u` and
is natural as a state (`ReplayTable.PetalInteriorClear`). From it, the fold is one writer step: value, well-formedness,
nodes, ribbons and words, the typing of the route and planarity (`ReplayTable.petalFold_step`,
`ReplayTable.petalClear_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The interior of the petal in the form `ψ' = L ω_N`** (Lemma 14.11): the nodes `O` with internal ribbons `IO` have
the outer ribbons `u` (the loop ribbon, on the loop strip) and `r` (the gathered vacuum of the word `N`) only; read from
`r` to `u` they are natural for the passage of the strand of the shore `s`, pointwise in the colours of the other
ribbons; and they form a disk on `u`, `r`. -/
structure PetalInterior (m : Macro) (s : Bool) (N Y : Word) (u r : ℕ) (IO : List ℕ) (O : List MacroVertex) : Prop where
  ports : (portList O).Perm (IO ++ (IO ++ [u,r]))
  nodup : IO.Nodup
  natural : ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass s) N Y
    (fun y x => regionValue T.alphabet m.1 (macroWord m) IO O (Function.update (Function.update c u y) r x))
  disk : DiskOn O [u,r]

/-- **The interior of the petal with no vacuum of the strand of the hub** (Section 14): the nodes `O` with
internal ribbons `IO` have the outer ribbon `u` only, are natural as a state for the passage of the strand of the shore
`s`, pointwise in the colours of the other ribbons, and form a disk on `u`. -/
structure PetalInteriorClear (m : Macro) (s : Bool) (Y : Word) (u : ℕ) (IO : List ℕ) (O : List MacroVertex) : Prop where
  ports : (portList O).Perm (IO ++ (IO ++ [u]))
  nodup : IO.Nodup
  natural : ∀ c : ℕ → List ℕ, IsNaturalState T.old.dim T.q (T.pass s) Y
    (fun y => regionValue T.alphabet m.1 (macroWord m) IO O (Function.update c u y))
  disk : DiskOn O [u]

/-- **The fold of the petal as one writer step** (Lemma 14.11): from the interior in the form `ψ' = L ω_N`, the
region of the hub COPY node (reading the two ends of the loop next to each other), the vacuum, the bare corner and the
loop strip is replaced; the value is multiplied by `d_Q^(1/2)`; the drawing stays well formed, keeps the typing of the
route when the decoder of the vacuum is listed at its type `[Nᵛ, A]`, and stays plane; the rest is kept; the ribbons
`ℓ₁`, `la`, `u` leave and `ℓd`, `h` enter. -/
theorem petalFold_step (R : RouteTyping) (one : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (X : T.FoldedExtraction) (ω : ℕ) (hω : ω ∈ T.vacua s) (ℓ₁ ℓ₂ la u vo r a b rs ℓd h : ℕ) (X₁ IO : List ℕ)
    (O Z : List MacroVertex) (Y : Word)
    (int : T.PetalInterior m s [(X.vacLetter ω,true)] Y u r IO O)
    (hn : m.2.2.Perm (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ [] O ++ Z))
    (distinct : [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b].Nodup)
    (apart : ∀ e ∈ X₁, e ∉ [ℓ₁,la,r,u,ℓd,h,rs] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b])
    (freshOut : ∀ e ∈ [rs,ℓd,h], e ∉ m.2.1.map Prod.fst)
    (w₁ : macroWord m ℓ₁ = [(T.L.strand s,false)]) (wla : macroWord m la = [(T.L.strand s,false)])
    (w₂ : macroWord m ℓ₂ = [(T.L.strand s,false)])
    (wr : macroWord m r = [(X.vacLetter ω,true)]) (wu : macroWord m u = Y) (wvo : macroWord m vo = Y)
    (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters)
    (wa : macroWord m a = [(T.L.host,false)]) (wb : macroWord m b = [(T.L.host,false)]) :
    macroDenote T.alphabet m =
        (X.vacScale ω : K) * macroDenote T.alphabet (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O) ∧
      (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O).WellFormed ∧
      ((R.listOne (X.vacDecoder ω) = false →
        (([] : Word), [(X.vacLetter ω,true), (T.L.strand s,false)]) ∈ R.types (X.vacDecoder ω) ∧
          (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels)) →
        TypedStep T R m (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O)) ∧
      (m.toMap.IsPlanar → (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O).toMap.IsPlanar) ∧
      (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O).2.2.Perm
        (Z ++ T.foldOut s X ω ℓ₂ u vo r ℓd h a b X₁ [] O) ∧
      (∀ e, e ∈ (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O).2.1.map Prod.fst ↔
        (e ∈ m.2.1.map Prod.fst ∧ e ∉ [ℓ₁,la,u]) ∨ e = ℓd ∨ e = h) ∧
      (∀ e, e ∉ [ℓ₁,la,u,ℓd,h] → macroWord (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O) e =
        macroWord m e) ∧
      macroWord (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O) ℓd = macroWord m ℓ₁ ∧
      macroWord (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O) h = macroWord m a := by
  have apart' : ∀ e ∈ X₁ ++ [], e ∉ [ℓ₁,la,r,u,ℓd,h,rs] ∧ e ∉ IO := by simpa using apart
  obtain ⟨val,wf',nodes,ws,names,words,wℓd,wh⟩ := T.petalFold_spec m wf s X ω hω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ []
    IO O Z Y hn distinct apart' ioApart int.nodup int.ports freshOut w₁ wla w₂ wr wu wvo oldY wa wb int.natural
  exact ⟨val,wf',fun vacDec => T.petalFold_typed R one m wf s X ω hω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O Z Y hn
    distinct apart' ioApart int.nodup int.ports freshOut w₁ wla w₂ wr wu wvo oldY wa wb int.natural vacDec,
    T.petalFold_isPlanar m wf s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ IO O Z hn distinct apart ioApart int.ports freshOut
      int.disk,nodes,names,words,wℓd,wh⟩

/-- **The loop around a transparent interior leaves, as one writer step** (Section 14): value kept,
well-formedness, typing of the route, planarity, nodes, ribbons and words. -/
theorem petalClear_step (R : RouteTyping) (one : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (ℓ₁ ℓ₂ la u vo : ℕ) (X₁ IO : List ℕ) (O Z : List MacroVertex) (Y : Word)
    (int : T.PetalInteriorClear m s Y u IO O)
    (hn : m.2.2.Perm (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ [] O ++ Z))
    (distinct : [ℓ₁,la,u,vo,ℓ₂].Nodup)
    (apart : ∀ e ∈ X₁, e ∉ [ℓ₁,la,u] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,u,vo,ℓ₂])
    (w₁ : macroWord m ℓ₁ = [(T.L.strand s,false)]) (wla : macroWord m la = [(T.L.strand s,false)])
    (w₂ : macroWord m ℓ₂ = [(T.L.strand s,false)])
    (wu : macroWord m u = Y) (wvo : macroWord m vo = Y) (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ [] IO O) ∧
      (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ [] IO O).WellFormed ∧
      TypedStep T R m (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ [] IO O) ∧
      (m.toMap.IsPlanar → (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ [] IO O).toMap.IsPlanar) ∧
      (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ [] IO O).2.2.Perm (Z ++ T.clearOut ℓ₂ u vo X₁ [] O) ∧
      (∀ e, e ∈ (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ [] IO O).2.1.map Prod.fst ↔
        e ∈ m.2.1.map Prod.fst ∧ e ∉ [ℓ₁,la,u]) ∧
      (∀ e, e ∉ [ℓ₁,la,u] → macroWord (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ [] IO O) e = macroWord m e) := by
  have apart' : ∀ e ∈ X₁ ++ [], e ∉ [ℓ₁,la,u] ∧ e ∉ IO := by simpa using apart
  obtain ⟨val,wf',nodes,ws,names,words⟩ := T.petalClear_spec m wf s ℓ₁ ℓ₂ la u vo X₁ [] IO O Z Y hn distinct apart'
    ioApart int.nodup int.ports w₁ wla w₂ wu wvo oldY int.natural
  exact ⟨val,wf',T.petalClear_typed R one m wf s ℓ₁ ℓ₂ la u vo X₁ [] IO O Z Y hn distinct apart' ioApart int.nodup
    int.ports w₁ wla w₂ wu wvo oldY int.natural,
    T.petalClear_isPlanar m wf s ℓ₁ ℓ₂ la u vo X₁ IO O Z hn ioApart int.ports int.disk,nodes,names,words⟩

end ReplayTable

end SymPlGH.Record.Direct
