/- veil: the axiom audit of the release, from a separate file. Expected: for both tags, axiom_declarations=0,
sorryAx_dependents=0, nonallowlisted=0; the only extern or implemented_by entries are the compiler's `ctorIdx` of the
inductive types declared in Veil/ (18 at release 47, none under the tag `restart`), and the only unsafe entries are
their `ctorIdx._impl` and the compiler's `_unsafe_rec` copies of recursive definitions (108 at release 47), as
scripts/check_audit.py requires. -/
import VeilAudit.Core
import Veil.Gate
import Veil.Ledger
import Veil.Continuation
import Veil.TopSum
import Veil.RoleLottery
import Veil.Caps
import Veil.Generations
import Veil.Findings
import Veil.Authorization
import Veil.Restriction
import Veil.Incentives
import Veil.Judges
import Veil.Deposit
import Veil.History
import Veil.Round
import Veil.Removal
import Veil.Bottleneck
import Veil.Defenses
import Veil.Checks
import Veil.Values
import Veil.Risk
import Veil.Horizon
import Veil.Viability
import Veil.Mixtures
import Veil.MixturesControls
import Veil.Gates
import Veil.GatesControls
import Veil.Worked
import Veil.WorkedControls
import Veil.Program
import Veil.ProgramControls
import Veil.Guarantee
import Veil.GuaranteeControls
import Veil.Draws
import Veil.DrawsControls
import Veil.Levers
import Veil.LeversControls
import Veil.Spillover
import Veil.SpilloverControls
import Veil.ThreeLines
import Veil.ThreeLinesControls
import Veil.Evidence
import Veil.EvidenceControls
import Veil.Kernel
import Veil.KernelControls
import Veil.KernelCases
import Veil.KernelCasesControls
import Veil.Counts
import Veil.CountsControls
import Veil.Install
import Veil.InstallControls
import Veil.Panels
import Veil.PanelsControls
import Veil.Redraw
import Veil.RedrawControls
import Veil.Levels
import Veil.LevelsControls
import Veil.Ancestry
import Veil.AncestryControls
import Veil.Records
import Veil.RecordsControls
import Veil.Lifetime
import Veil.LifetimeControls
import Veil.Shares
import Veil.SharesControls
import Veil.Reports
import Veil.ReportsControls
import Veil.Effects
import Veil.EffectsControls
import Veil.Sustain
import Veil.SustainControls
import Veil.Survival
import Veil.SurvivalControls
import Veil.Rule
import Veil.RuleControls
import Veil.Regime
import Veil.RegimeControls
import Veil.Channels
import Veil.ChannelsControls
import Veil.Limits
import Veil.LimitsControls
import Veil.Tiers
import Veil.TiersControls
import Veil.Measured
import Veil.MeasuredControls
import Veil.Turnover
import Veil.TurnoverControls
import Veil.Boundary
import Veil.BoundaryControls
import Veil.Trials
import Veil.TrialsControls
import Veil.Routing
import Veil.RoutingControls
import Veil.GuaranteeStopped
import Veil.GuaranteeStoppedControls
import Veil.LeversReferee
import Veil.LeversRefereeControls
import Veil.KernelLimits
import Veil.KernelLimitsControls
import Veil.Stock
import Veil.StockControls
import Veil.Threats
import Veil.ThreatsControls
import Veil.LedgerForever
import Veil.LedgerForeverControls
import Veil.PanelsII
import Veil.PanelsIIControls
import Veil.MeasuredII
import Veil.MeasuredIIControls
import Veil.RoundII
import Veil.RoundIIControls
import Veil.BottleneckII
import Veil.BottleneckIIControls
import Veil.LevelsII
import Veil.LevelsIIControls
import Veil.Guarantee2
import Veil.Guarantee2Controls
import Veil.Panels3
import Veil.Panels3Controls
import Veil.Stock2
import Veil.Stock2Controls
import Veil.Menu2
import Veil.Menu2Controls
import Veil.ThreeLinesII
import Veil.ThreeLinesIIControls
import Veil.EntryII
import Veil.EntryIIControls
import Veil.Frontier
import Veil.FrontierControls
import Veil.Rest
import Veil.RestControls
import Veil.Final
import Veil.FinalControls
import Veil.MeasuredIII
import Veil.MeasuredIIIControls
import Veil.KernelExec
import Veil.Capstone
import Veil.CapstoneControls
import Veil.Review5
import Veil.Review5Controls
import Veil.Leftovers
import Veil.LeftoversControls
import Veil.Gates2
import Veil.Gates2Controls
import Veil.Guarantee3
import Veil.Guarantee3Controls
import Veil.Panels4
import Veil.Panels4Controls
import Veil.Stock3
import Veil.Stock3Controls
import Veil.Streamline
import Veil.StreamlineControls
import Veil.Review7
import Veil.Review7Controls
import Veil.Review8
import Veil.Review8Controls
import Veil.Review9
import Veil.Review9Controls
import Veil.Review10
import Veil.Review10Controls
import Veil.Review11
import Veil.Review11Controls
import Veil.Review12
import Veil.Review12Controls
import Veil.Efficiency
import Veil.EfficiencyControls
import Veil.OutsideStock
import Veil.OutsideStockControls
import Veil.InBrief
import Veil.InBriefControls
import Veil.Simulations
import Veil.SimulationsControls
import Veil.Sampling
import Veil.SamplingControls
import Veil.Safeguards
import Veil.SafeguardsControls
import Veil.InBriefII
import Veil.InBriefIIB
import Veil.InBriefIIControls
import Veil.Interception
import Veil.InterceptionControls
import Veil.GenerationsII
import Veil.GenerationsIIB
import Veil.GenerationsIIControls
import Veil.RegimeII
import Veil.RegimeIIB
import Veil.RegimeIIControls
import Veil.LimitsII
import Veil.LimitsIIB
import Veil.LimitsIIControls
import Veil.Building
import Veil.BuildingControls
import Veil.Contract
import Veil.ContractB
import Veil.ContractControls
import Veil.SimulationsII
import Veil.SimulationsIIB
import Veil.SimulationsIIControls
import Veil.Studies
import Veil.StudiesB
import Veil.StudiesControls
import Veil.Advise
import Veil.AdviseControls
import Veil.AdviseProps
import Veil.AdvisePropsControls
import Veil.AdviseScale
import Veil.AdviseScaleControls
import Veil.Decompose
import Veil.DecomposeControls
import Veil.Formulas
import Veil.FormulasControls
import Veil.Recovering
import Veil.RecoveringControls
import Veil.RecoveringII
import Veil.RecoveringIIControls
import Veil.RecoveringIII
import Veil.RecoveringIIIControls
import Veil.FourConditions
import Veil.FourConditionsControls
import Veil.JoinedLaw
import Veil.JoinedLawControls
import Veil.JoinedLawII
import Veil.JoinedLawIIControls
import Veil.HiddenFields
import Veil.HiddenFieldsControls
import Veil.StandbySeats
import Veil.StandbySeatsControls
import Veil.RemovalDebit
import Veil.RemovalDebitControls
import Veil.Substitution
import Veil.SubstitutionControls
import Veil.ServiceOrder
import Veil.ServiceOrderControls
import Veil.AdvicePlans
import Veil.AdvicePlansControls
import Veil.CapsPlants
import Veil.CapsPlantsControls
import Veil.Chooser
import Veil.ChooserControls
import Veil.Pause
import Veil.PauseControls
import Veil.BlindRace
import Veil.BlindRaceControls
import Veil.ReleaseCharge
import Veil.ReleaseChargeControls
import Veil.GrowingLevel
import Veil.GrowingLevelControls
import Veil.AssumedAdversary
import Veil.AssumedAdversaryControls
import Veil.CaptureHorizon
import Veil.CaptureHorizonControls
import Veil.AdviceHardness
import Veil.AdviceHardnessControls
import Veil.StandingHold
import Veil.StandingHoldControls
import Veil.Tolerance
import Veil.ToleranceControls
import Veil.WeighedAccount
import Veil.WeighedAccountControls
import Veil.Judgment
import Veil.JudgmentControls
import Veil.LedgerSpace
import Veil.LedgerSpaceControls
import Veil.JointDraws
import Veil.JointDrawsControls
import Veil.LateGrading
import Veil.LateGradingControls
import Veil.ReviewAdds
import Veil.ReviewAddsControls
import Veil.FindingsLimit
import Veil.FindingsLimitControls
import Veil.PresentCount
import Veil.PresentCountControls
import Veil.UnitsPersist
import Veil.UnitsPersistControls
import Veil.SharesApart
import Veil.SharesApartControls
import Veil.Priority
import Veil.PriorityControls
import Veil.AdviceRest
import Veil.AdviceRestControls
import Veil.ScheduleRest
import Veil.ScheduleRestControls
import Veil.AdviceTree
import Veil.AdviceTreeControls
import Veil.StockRest
import Veil.StockRestControls
import Veil.PanelRest
import Veil.PanelRestControls
import Veil.QueueRest
import Veil.QueueRestControls
import Veil.TextRemarks
import Veil.TextRemarksControls
import Veil.PanelMoments
import Veil.PanelMomentsControls
import Veil.WearOut
import Veil.WearOutControls
import Veil.ShortBounds
import Veil.ShortBoundsControls
import Veil.ShortBoundsII
import Veil.ShortBoundsIIControls
import Veil.ShortBoundsIII
import Veil.ShortBoundsIIIControls
import Veil.GuardCounts
import Veil.GuardCountsControls
import Veil.TextRemarksII
import Veil.TextRemarksIIControls
import Veil.GreedyBudget
import Veil.GreedyBudgetControls
import Veil.StepCounts
import Veil.StepCountsControls
import Veil.FewBags
import Veil.FewBagsControls
import Veil.LastParts
import Veil.LastPartsControls
import Veil.PolyTime
import Veil.HardProblems
import Veil.PolyTimeControls
import Veil.GateHardness
import Veil.GateSort
import Veil.TuringLink
import Veil.GateHardnessControls
import Veil.AdviceNPTools
import Veil.AdviceNP
import Veil.AdviceNPSearch
import Veil.AdviceNPReadOnce
import Veil.AdviceNPTuring
import Veil.AdviceNPControls
import Veil.AdviceCostTools
import Veil.AdviceCostBinary
import Veil.AdviceCostTables
import Veil.AdviceCost
import Veil.AdviceCostSearch
import Veil.AdviceCostTerms
import Veil.AdviceCostChecker
import Veil.AdviceCostLedger
import Veil.AdviceCostTuring
import Veil.AdviceCostControls
import VeilCtl.Restart

run_cmd VeilAudit.run "veil" #[`Veil.Gate, `Veil.Ledger, `Veil.Continuation, `Veil.TopSum,
  `Veil.RoleLottery, `Veil.Caps, `Veil.Generations, `Veil.Findings, `Veil.Authorization, `Veil.Restriction,
  `Veil.Incentives, `Veil.Judges, `Veil.Deposit, `Veil.History,
  `Veil.Round, `Veil.Removal, `Veil.Bottleneck, `Veil.Defenses, `Veil.Checks, `Veil.Values, `Veil.Risk,
  `Veil.Horizon, `Veil.Viability, `Veil.Mixtures, `Veil.MixturesControls, `Veil.Gates, `Veil.GatesControls,
  `Veil.Worked, `Veil.WorkedControls, `Veil.Program, `Veil.ProgramControls, `Veil.Guarantee, `Veil.GuaranteeControls,
  `Veil.Draws, `Veil.DrawsControls, `Veil.Levers, `Veil.LeversControls, `Veil.Spillover, `Veil.SpilloverControls,
  `Veil.ThreeLines, `Veil.ThreeLinesControls, `Veil.Evidence, `Veil.EvidenceControls, `Veil.Kernel,
  `Veil.KernelControls, `Veil.KernelCases, `Veil.KernelCasesControls, `Veil.Counts, `Veil.CountsControls,
  `Veil.Install, `Veil.InstallControls, `Veil.Panels, `Veil.PanelsControls, `Veil.Redraw, `Veil.RedrawControls,
  `Veil.Levels, `Veil.LevelsControls, `Veil.Ancestry, `Veil.AncestryControls, `Veil.Records, `Veil.RecordsControls,
  `Veil.Lifetime, `Veil.LifetimeControls, `Veil.Shares, `Veil.SharesControls, `Veil.Reports, `Veil.ReportsControls,
  `Veil.Effects, `Veil.EffectsControls, `Veil.Sustain, `Veil.SustainControls, `Veil.Survival,
  `Veil.SurvivalControls, `Veil.Rule, `Veil.RuleControls, `Veil.Regime, `Veil.RegimeControls, `Veil.Channels,
  `Veil.ChannelsControls, `Veil.Limits, `Veil.LimitsControls, `Veil.Tiers, `Veil.TiersControls, `Veil.Measured,
  `Veil.MeasuredControls, `Veil.Turnover, `Veil.TurnoverControls, `Veil.Boundary, `Veil.BoundaryControls,
  `Veil.Trials, `Veil.TrialsControls, `Veil.Routing, `Veil.RoutingControls, `Veil.GuaranteeStopped,
  `Veil.GuaranteeStoppedControls, `Veil.LeversReferee, `Veil.LeversRefereeControls, `Veil.KernelLimits,
  `Veil.KernelLimitsControls, `Veil.Stock, `Veil.StockControls, `Veil.Threats, `Veil.ThreatsControls,
  `Veil.LedgerForever, `Veil.LedgerForeverControls, `Veil.PanelsII, `Veil.PanelsIIControls, `Veil.MeasuredII,
  `Veil.MeasuredIIControls, `Veil.RoundII, `Veil.RoundIIControls, `Veil.BottleneckII, `Veil.BottleneckIIControls,
  `Veil.LevelsII, `Veil.LevelsIIControls, `Veil.Guarantee2, `Veil.Guarantee2Controls, `Veil.Panels3,
  `Veil.Panels3Controls, `Veil.Stock2, `Veil.Stock2Controls, `Veil.Menu2, `Veil.Menu2Controls, `Veil.ThreeLinesII,
  `Veil.ThreeLinesIIControls, `Veil.EntryII, `Veil.EntryIIControls, `Veil.Frontier, `Veil.FrontierControls,
  `Veil.Rest, `Veil.RestControls, `Veil.Final, `Veil.FinalControls, `Veil.MeasuredIII, `Veil.MeasuredIIIControls,
  `Veil.KernelExec, `Veil.Capstone, `Veil.CapstoneControls, `Veil.Review5, `Veil.Review5Controls, `Veil.Leftovers,
  `Veil.LeftoversControls, `Veil.Gates2, `Veil.Gates2Controls, `Veil.Guarantee3, `Veil.Guarantee3Controls,
  `Veil.Panels4, `Veil.Panels4Controls, `Veil.Stock3, `Veil.Stock3Controls, `Veil.Streamline, `Veil.StreamlineControls,
  `Veil.Review7, `Veil.Review7Controls, `Veil.Review8, `Veil.Review8Controls, `Veil.Review9,
  `Veil.Review9Controls, `Veil.Review10, `Veil.Review10Controls, `Veil.Review11, `Veil.Review11Controls,
  `Veil.Review12, `Veil.Review12Controls,
  `Veil.Efficiency, `Veil.EfficiencyControls,
  `Veil.OutsideStock, `Veil.OutsideStockControls,
  `Veil.InBrief, `Veil.InBriefControls,
  `Veil.Simulations, `Veil.SimulationsControls, `Veil.Sampling, `Veil.SamplingControls, `Veil.Safeguards, `Veil.SafeguardsControls,
  `Veil.InBriefII, `Veil.InBriefIIB, `Veil.InBriefIIControls, `Veil.Interception, `Veil.InterceptionControls, `Veil.GenerationsII, `Veil.GenerationsIIB, `Veil.GenerationsIIControls, `Veil.RegimeII, `Veil.RegimeIIB, `Veil.RegimeIIControls, `Veil.LimitsII, `Veil.LimitsIIB, `Veil.LimitsIIControls, `Veil.Building, `Veil.BuildingControls, `Veil.Contract, `Veil.ContractB, `Veil.ContractControls, `Veil.SimulationsII, `Veil.SimulationsIIB, `Veil.SimulationsIIControls, `Veil.Studies, `Veil.StudiesB, `Veil.StudiesControls,
  `Veil.Advise, `Veil.AdviseControls, `Veil.AdviseProps, `Veil.AdvisePropsControls, `Veil.AdviseScale, `Veil.AdviseScaleControls, `Veil.Decompose, `Veil.DecomposeControls, `Veil.Formulas, `Veil.FormulasControls,
  `Veil.Recovering, `Veil.RecoveringControls, `Veil.RecoveringII, `Veil.RecoveringIIControls, `Veil.RecoveringIII,
  `Veil.RecoveringIIIControls, `Veil.FourConditions, `Veil.FourConditionsControls, `Veil.JoinedLaw,
  `Veil.JoinedLawControls, `Veil.JoinedLawII, `Veil.JoinedLawIIControls, `Veil.HiddenFields,
  `Veil.HiddenFieldsControls, `Veil.StandbySeats, `Veil.StandbySeatsControls, `Veil.RemovalDebit,
  `Veil.RemovalDebitControls, `Veil.Substitution, `Veil.SubstitutionControls, `Veil.ServiceOrder,
  `Veil.ServiceOrderControls, `Veil.AdvicePlans, `Veil.AdvicePlansControls, `Veil.CapsPlants,
  `Veil.CapsPlantsControls, `Veil.Chooser, `Veil.ChooserControls, `Veil.Pause, `Veil.PauseControls,
  `Veil.BlindRace, `Veil.BlindRaceControls, `Veil.ReleaseCharge, `Veil.ReleaseChargeControls, `Veil.GrowingLevel,
  `Veil.GrowingLevelControls, `Veil.AssumedAdversary, `Veil.AssumedAdversaryControls, `Veil.CaptureHorizon,
  `Veil.CaptureHorizonControls, `Veil.AdviceHardness, `Veil.AdviceHardnessControls, `Veil.StandingHold,
  `Veil.StandingHoldControls, `Veil.Tolerance, `Veil.ToleranceControls, `Veil.WeighedAccount,
  `Veil.WeighedAccountControls, `Veil.Judgment, `Veil.JudgmentControls,
  `Veil.LedgerSpace, `Veil.LedgerSpaceControls, `Veil.JointDraws, `Veil.JointDrawsControls, `Veil.LateGrading,
  `Veil.LateGradingControls, `Veil.ReviewAdds, `Veil.ReviewAddsControls, `Veil.FindingsLimit,
  `Veil.FindingsLimitControls, `Veil.PresentCount, `Veil.PresentCountControls, `Veil.UnitsPersist,
  `Veil.UnitsPersistControls, `Veil.SharesApart, `Veil.SharesApartControls, `Veil.Priority, `Veil.PriorityControls,
  `Veil.AdviceRest, `Veil.AdviceRestControls, `Veil.ScheduleRest, `Veil.ScheduleRestControls, `Veil.AdviceTree,
  `Veil.AdviceTreeControls, `Veil.StockRest, `Veil.StockRestControls, `Veil.PanelRest, `Veil.PanelRestControls,
  `Veil.QueueRest, `Veil.QueueRestControls, `Veil.TextRemarks, `Veil.TextRemarksControls, `Veil.PanelMoments,
  `Veil.PanelMomentsControls, `Veil.WearOut, `Veil.WearOutControls, `Veil.ShortBounds, `Veil.ShortBoundsControls,
  `Veil.ShortBoundsII, `Veil.ShortBoundsIIControls, `Veil.ShortBoundsIII, `Veil.ShortBoundsIIIControls,
  `Veil.GuardCounts, `Veil.GuardCountsControls, `Veil.TextRemarksII, `Veil.TextRemarksIIControls, `Veil.GreedyBudget,
  `Veil.GreedyBudgetControls, `Veil.StepCounts, `Veil.StepCountsControls, `Veil.FewBags, `Veil.FewBagsControls,
  `Veil.LastParts, `Veil.LastPartsControls,
  `Veil.PolyTime, `Veil.HardProblems, `Veil.PolyTimeControls, `Veil.GateHardness, `Veil.GateSort, `Veil.TuringLink,
  `Veil.GateHardnessControls, `Veil.AdviceNPTools, `Veil.AdviceNP, `Veil.AdviceNPSearch, `Veil.AdviceNPReadOnce,
  `Veil.AdviceNPTuring, `Veil.AdviceNPControls, `Veil.AdviceCostTools, `Veil.AdviceCostBinary, `Veil.AdviceCostTables,
  `Veil.AdviceCost, `Veil.AdviceCostSearch, `Veil.AdviceCostTerms, `Veil.AdviceCostChecker, `Veil.AdviceCostLedger,
  `Veil.AdviceCostTuring, `Veil.AdviceCostControls]
run_cmd VeilAudit.run "restart" #[`VeilCtl.Restart]
