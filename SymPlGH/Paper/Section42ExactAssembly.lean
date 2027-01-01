module

public import SymPlGH.Decision.Even.Exist.Holds
public import SymPlGH.Paper.Section42ExactWitness
public import SymPlGH.Paper.Section42FlatReadings
public import SymPlGH.Paper.Section42TestedNative

/-!
# The lists of a witness of the sentence of the even case are native

At a witness of the augmented sentence of a certificate of the even case (`EvenWitness`), the matrices are the filled
matrices `fillA s lay A v a` with list vectors `v` in the native spaces `WN` of a native class. Every member of a flat
list of the slot model of these matrices is then a list vector, and lies in the native space of its type
(`flatL_mem_WN`).

The vectors tested by the certificate are readings of two kinds of native maps: maps from the mark leg to the mark
leg, and effects on two mark legs. `NativePowers N lay V` says that these readings lie in a space `V` (in both orders
for the effects). Under it, the certified space of a witness lies in `V` (`slotCertifiedSpace_le_of_nativePowers`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even SymPlGH.Decision.Even.Cert

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {sz : ELtr → ℕ} {N : NClass sz} {nN : ℕ}
  {v : Key → ℕ → FM} {a : ℕ → ℕ → ℂ}

/-- **The members of the flat lists of a filled model are its native list vectors**: for list vectors `v` in the
native spaces `WN`, every member of the flat list of a reached type of a model of the filled matrices lies in the
native space of the key of the type. -/
theorem flatL_mem_WN (hsz : ESizes s lay sz) (hv : VecsIn N s lay nN v)
    (M : Model (evenAug s lay) (fillA s lay A v a)) (Dt : M.WData) (h : EvenFlat M.r M.R M.D)
    (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d) (hok : LayOK s lay)
    {t : JType (alphaOf M Dt h hP hE lay)} {F : FM} (hF : F ∈ flatL M Dt h hP hE t)
    (hr : Reach (alphaOf M Dt h hP hE lay) t) : F ∈ WN N lay nN (keyOf M Dt h hP hE t) := by
  obtain ⟨m, hm, rfl⟩ := mem_flatL M Dt h hP hE hF
  have hk := keyOf_mem M Dt h hP hE hok t hr
  have hmw := lt_of_lt_of_le hm (nOf_le_wid hk)
  have hin := hv _ hk m hm
  rw [Shape.mat, fill_list hk hm, evenAug_rows_listSlot s lay hk hmw, evenAug_cols_listSlot s lay hk hmw,
    fbox_of_boxed (wn_le_boxSub hsz _ hin)]
  exact hin

/-- The flat index of a replica tuple of the mark leg. -/
abbrev markIdx {q : ℕ} (m : Fin 4 → Fin q) : ℕ := (finFunctionFinEquiv m : ℕ)

/-- **The native readings of the mark leg lie in a space `V`**: for every native map `F` from the mark leg to the mark
leg, its reading `T(m, m') = F(m', m)` lies in `V`; for every native effect `G` on two mark legs, its readings
`T(m, m') = G(0, (m, m'))` and `T(m, m') = G(0, (m', m))` lie in `V`. -/
def NativePowers (N : NClass sz) (lay : EvenLayout)
    (V : Submodule ℂ (Matrix (Fin 4 → Fin lay.q) (Fin 4 → Fin lay.q) ℂ)) : Prop :=
  (∀ F ∈ N.N [.kind lay.mk] [.kind lay.mk], (Matrix.of fun m m' => F (markIdx m') (markIdx m)) ∈ V) ∧
  (∀ G ∈ N.N [.kind lay.mk, .kind lay.mk] [],
    (Matrix.of fun m m' => G 0 (markIdx m * lay.P + markIdx m')) ∈ V ∧
    (Matrix.of fun m m' => G 0 (markIdx m' * lay.P + markIdx m)) ∈ V)

/-- **The certified space of a witness lies in a space containing the native readings**: at matrices filled with
native list vectors, whose slot model passes its checks, if the readings of the native maps of the mark leg lie in
`V`, then the certified space lies in `V`. -/
theorem slotCertifiedSpace_le_of_nativePowers (hI : IntervalLaws s lay A N nN) (hv : VecsIn N s lay nN v)
    (ha : (evenAug s lay).ActionChecks (fillA s lay A v a)) (hs : ScalarRef (evenAug s lay) (fillA s lay A v a))
    (hD : (Shape.slotModel ha).slotDt.Matches)
    (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    {V : Submodule ℂ (Matrix (Fin 4 → Fin lay.q) (Fin 4 → Fin lay.q) ℂ)} (hNP : NativePowers N lay V) :
    slotCertifiedSpace ha hs hI.ok hI.replica hl ≤ V := by
  have h := Shape.slotModel_evenFlat ha hs hI.ok.nsym
  have ht := Shape.slotModel_trivFlat ha hs hI.ok.nsym
  have hP := hl.unitary
  have hE := hl.isometric
  refine (certifiedSpace_le_span_readings (rep_dec (Shape.slotModel ha) _ h hP hE lay)).trans
    (Submodule.span_le.2 ?_)
  rintro T (⟨S, hS, rfl⟩ | ⟨i, j, b, hb, X, hX, Y, hY, rfl | rfl⟩)
  · have hW := flatL_mem_WN hI.sizes hv (Shape.slotModel ha) _ h hP hE hI.ok hS rfl
    have h1 := twoMark_native (k := lay.mk) hW
    have hF := N.mem_of_append_unit_right (Y := [.kind lay.mk]) (N.mem_of_cons_unit_right h1)
    exact hNP.1 _ hF
  all_goals
    have hXW := flatL_mem_WN hI.sizes hv (Shape.slotModel ha) _ h hP hE hI.ok hX rfl
    have hYW := flatL_mem_WN hI.sizes hv (Shape.slotModel ha) _ h hP hE hI.ok hY rfl
    have hX' := oneMark_native (k := lay.mk) hXW
    have hY' := oneMark_native (k := lay.mk) hYW
    obtain ⟨t, htg, hel, ht1, hev⟩ := dec_at (Shape.slotModel ha) _ h hP hE hI.ok hD hl.slots ht i j b
    have ht0 : t.1 = 0 := by rw [ht1, hb]; rfl
    obtain ⟨-, F, hFN, hFev, -⟩ := nev_decToks hI (ocode_le i) (ocode_le j) t
      (htg ▸ getD_mem_of_lt hel _) (v := v) (a := a)
    have e1 := hev.mres
    have e2 := hFev.mres
    rw [e1] at e2
    have hDF := (Prod.mk.inj (Prod.mk.inj (Option.some.inj e2)).2).2
    rw [ht0] at hFN
    rw [← hDF] at hFN
    have hC := contraction_native N hX' hY' hFN
    have hG := N.mem_of_cons_unit_right (Y := []) hC
    have e3 : eszL sz [ELtr.rem 0] = 1 := N.eszL_unit
    have e4 : ∀ c, eszL sz [ELtr.rem c] = dimC s c := fun c => by simp [eszL, hI.sizes.rem]
    have e5 : eszL sz [ELtr.kind lay.mk] = lay.P := by simp [eszL, hI.sizes.kind, EvenLayout.P]
    have e6 : ∀ c c', eszL sz [ELtr.rem c, ELtr.rem c'] = dimC s c * dimC s c' := fun c c' => by
      simp [eszL, hI.sizes.rem]
    have e7 : eszL sz [ELtr.kind lay.mk, ELtr.kind lay.mk] = lay.P * lay.P := by
      simp [eszL, hI.sizes.kind, EvenLayout.P]
    rw [e3, e4, e4, e5, e6, e7] at hG
    simp only [hn_n (Shape.slotModel ha) _ h hP hE hI.ok, pn_n] at *
  · exact (hNP.2 _ hG).1
  · exact (hNP.2 _ hG).2

/-- **`NativePowers` is monotone in the space.** -/
theorem NativePowers.mono {N : NClass sz} {lay : EvenLayout}
    {V V' : Submodule ℂ (Matrix (Fin 4 → Fin lay.q) (Fin 4 → Fin lay.q) ℂ)} (h : NativePowers N lay V)
    (hV : V ≤ V') : NativePowers N lay V' :=
  ⟨fun F hF => hV (h.1 F hF), fun G hG => ⟨hV (h.2 G hG).1, hV (h.2 G hG).2⟩⟩

end SymPlGH.Decision.Even.Exist
