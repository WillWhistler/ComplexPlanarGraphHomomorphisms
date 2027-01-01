module

public import SymPlGH.Paper.Section14PlusXcnMarker

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 1600000 in
/-- The actual occurrence of a nonempty wrap at a root key is at its cup.
Letter indices count from the other end for a reversed occurrence. -/
theorem xcn_root_letter
    {Δ : Disc Letter (Piece P)} (hΔ : Record.discAt' Cat leg cands K r r.rootNode = some Δ)
    (hv : Δ.Valid (plusKinds Cat r.program))
    (hx : Record.XcnAt Cat K r leg cands r.rootNode 0)
    (hsound : ∀ c ∈ (Record.bandRows Cat K r leg cands r.rootNode 0).1,
      BandRowIn (BandT Cat K r) Δ (Record.letterEs' Cat K r leg cands
        (Record.c1Ext Cat K r leg cands) r.rootNode 0).1 c)
    (hal : ∀ c ∈ (Record.bandRows Cat K r leg cands r.rootNode 0).1,
      BandKeyAlong Cat K r (Record.wrapEs' Cat K r leg cands r.rootNode 0).1 c)
    {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) r.rootNode 0).1.Pairwise
      (CoverApart extCov))
    (hone : ∀ base oT args x, extMap base oT rotOneTag args x = extMapOne base oT rotOneTag args x)
    (leaf : Disc Letter (Piece P) → Bool)
    {port Y : Word} {chi : Term Letter (Piece P)} {da : Disc Letter (Piece P)} {p : List Step}
    (hm : (Disc.wrap port Y chi da, p) ∈ discPrunedFamily leaf Δ) {k : OccKey}
    (hk : discKeyAt (Record.wrapKeys' Cat K r leg cands r.rootNode 0) p = some k)
    (hw : Y = portWordAt (Record.tws Cat K r) (k.1, (Record.occOf Cat K r k.2).rev))
    {j : ℕ} (hj : j < Y.length) :
    let i := if (Record.occOf Cat K r k.2).rev then Y.length - 1 - j else j
    let a := blockLetter (Record.tws Cat K r) k.1 (Record.occOf Cat K r k.2) j
    let c := flatten Cat r.program (Δ.term (plusKinds Cat r.program))
    Record.letterMapD' Cat K r leg cands (Record.c1Ext Cat K r leg cands) extMap c a =
      (compressedBase c p 0 + leafCount (Cat.idPorts r.program (leafPorts Cat r.program port)) + 2 * i, 0) ∧
    ∃ w b, (a.1, CExpr.cup (w, b)) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧ w < Cat.n0 r.program ∧
      (portWordAt (Cat.plusProgram r.program) (w, b))[a.2]? = Y[i]? := by
  intro i a c
  have hi : i < Y.length := by dsimp [i]; split <;> omega
  have hi' : (if (Record.occOf Cat K r k.2).rev then Y.length - 1 - i else i) = j := by
    dsimp [i]; split_ifs <;> omega
  have hletter : ((bandKeyStart Cat K r k).1, (bandKeyStart Cat K r k).2 + i) = a := by
    have hh := bandKeyStart_letter Cat K r hw rfl hi
    rw [hi'] at hh
    exact hh
  obtain ⟨⟨p',k'⟩, hfind', hkey⟩ := Option.map_eq_some_iff.mp hk
  have hp' : p' = p := by simpa using List.find?_some hfind'
  change k' = k at hkey
  subst p' k'
  have he := Record.wrapKeys'_mem_entry Cat K r leg cands hΔ leaf hm
    (S := Y) rfl (List.mem_of_find?_eq_some hfind')
  have hf := mem_family_of_mem_discPruned leaf Δ _ hm
  have hb := xcn_wrap_bound Cat K r leg cands hΔ hv (hx.1 Δ hΔ) hsound hal hf he
  obtain ⟨e,hem,hep,hec⟩ := hb.1 i hi
  obtain ⟨w,b,hl,hlt,hword⟩ := hb.2 (List.ne_nil_of_length_pos (by exact Nat.zero_lt_of_lt hj))
  rw [← hletter]
  refine ⟨?_, w,b,hl,hlt,hword i hi⟩
  have hsub : (Δ.term (plusKinds Cat r.program)).sub p =
      some ((Disc.wrap port Y chi da).term (plusKinds Cat r.program)) := (Disc.family_sub _ Δ hv _ hf).1
  have hoff : compressedBase c (p ++ [Step.compL, Step.tens_r]) 0 =
      compressedBase c p 0 + leafCount (Cat.idPorts r.program (leafPorts Cat r.program port)) := by
    unfold c
    rw [compressedBase_append_of _ _ _ _ _ (compressedSub_flatten hsub)]
    simp only [Disc.term, flatten, compressedBase]
  change e.1 ++ e.2.2.1 = p ++ [Step.compL, Step.tens_r] at hep
  refine letterMapD'_eq_of_apart Cat K r leg cands _ extMap hext _ hap hem ?_
  rw [BandCov.letterAt _ _ hone hec, hep, hoff]


end SymPlGH.Paper.Section14Composite
