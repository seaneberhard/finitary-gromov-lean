module
/- Adapted from the declaration audit in GrowthGap/Checks.lean by
Anish Gupta, revision 2e68fdef246ac4b50fc6c8b9e72a158409d532f5. Apache-2.0. -/
import all PowerGap.Reserve
import all PowerGap.Universe
import all PowerGap.Volume
import all PowerGap.Ascent
import all PowerGap.Baseline
import all PowerGap.Transfer
import all PowerGap.Grid
import all PowerGap.Splice
import all PowerGap.Escape
import all PowerGap.Sections
import all PowerGap.Subquotient
import all PowerGap.Normal
import all PowerGap.Derived
import all PowerGap.Quartic
import all PowerGap.Factors
import all PowerGap.MatrixOrder
import all PowerGap.Fee
import all PowerGap.Perm
import all PowerGap.Linear
import all PowerGap.PrimeActions
import all PowerGap.TwoLayers
import all PowerGap.Commute
import all PowerGap.Separation
import all PowerGap.Layers
import all PowerGap.Binary
import all PowerGap.PathCount
import all PowerGap.Stop
import all PowerGap.Perfect
import all PowerGap.Quotient
import all PowerGap.Radii
import all PowerGap.Alternative
import all PowerGap.Outside
import all PowerGap.Witness
import all PowerGap.Common
import all PowerGap.LogSquare
import all PowerGap.Metric
import all PowerGap.Both
import all PowerGap.Minimum
import all PowerGap.Test
import all PowerGap.Point
import all PowerGap.Form
import all PowerGap.Select
import all PowerGap.Clip
import all PowerGap.Tail
import all PowerGap.Retain
import all PowerGap.ScaleCut
import all PowerGap.Wave
import all PowerGap.Smooth
import all PowerGap.Ramp
import all PowerGap.Block
import all PowerGap.Source
import all PowerGap.Reach
import all PowerGap.Score
import all PowerGap.Peak
import all PowerGap.AtPeak
import all PowerGap.Probe
import all PowerGap.Charge
import all PowerGap.Retained
import all PowerGap.Model
import all PowerGap.Lost
import all PowerGap.Reentry
import all PowerGap.LayersCost
import all PowerGap.Angles
import all PowerGap.Trial
import all PowerGap.TwoSides
import all PowerGap.Discrete
import all PowerGap.Obstruction
import all PowerGap.Local
import all PowerGap.Matrices
import all PowerGap.StepSize
import all PowerGap.Iteration
import all PowerGap.Certificate
import all PowerGap.Slots
import all PowerGap.Exchange
import all PowerGap.Upgrade
import all PowerGap.Main
import all PowerGap.Polar
import all PowerGap.TraceProducts
import all PowerGap.Rotations
import all PowerGap.Horizon
import all PowerGap.Saving
import all PowerGap.Gain
import all PowerGap.Diameter
import all PowerGap.VolumeCost
import all PowerGap.Budget
import all PowerGap.SplitMetric
import all PowerGap.Parts
import all PowerGap.Selection
import all PowerGap.Spacing
import all PowerGap.TraceBlock
import all PowerGap.BlockTarget
import all PowerGap.Round
import all PowerGap.Budgets
import all PowerGap.Strong
import all PowerGap.Labels
import all PowerGap.Fix
import all PowerGap.Axis
import all PowerGap.Spectrum
import all PowerGap.Rigid
import all PowerGap.Threshold
import all PowerGap.Median
import all PowerGap.Embedding
import all PowerGap.LiftRigid
import all PowerGap.LocalCut
import all PowerGap.Weighted
import all PowerGap.WeightedNet
import all PowerGap.WeightedWords
import all PowerGap.Averaging
import all PowerGap.ShortLaw
import all PowerGap.LawCost
import all PowerGap.Means
import all PowerGap.Tilt
import all PowerGap.Reweighted
import all PowerGap.DiagonalOps
import all PowerGap.InvRoot
import all PowerGap.HighCut
import all PowerGap.Commutators
import all PowerGap.ComplexOn
import all PowerGap.RankError
import all PowerGap.SkewCut
import all PowerGap.Imaginary
import all PowerGap.Signs
import all PowerGap.ScalarFit
import all PowerGap.Alternatives
import all PowerGap.CentralPolar
import all PowerGap.CorrectUnit
import all PowerGap.Compress
import all PowerGap.Adjust
import all PowerGap.Stages
import all PowerGap.ScalarBlock
import all PowerGap.StageCost
import all PowerGap.StrongStages
import all PowerGap.Columns
import all PowerGap.Cap
import all PowerGap.Ready
import all PowerGap.ObtainReady
import all PowerGap.Record
import all PowerGap.RecordBounds
import all PowerGap.MatTensor
import all PowerGap.MatFrame
import all PowerGap.Rows
import all PowerGap.ScalarNorm
import all PowerGap.FlatTest
import all PowerGap.SpectralPeak
import all PowerGap.PairBudget
import all PowerGap.Marginal
import all PowerGap.FlatPair
import all PowerGap.SignAverage
import all PowerGap.GramMean
import all PowerGap.QuadMean
import all PowerGap.Contract
import all PowerGap.MultiGram
import all PowerGap.MultiCut
import all PowerGap.SampleMean
import all PowerGap.Raw
import all PowerGap.Purity
import all PowerGap.FlatSlice
import all PowerGap.SampleCost
import all PowerGap.PairSample
import all PowerGap.ProbeRows
import all PowerGap.Response
import all PowerGap.SampleMove
import all PowerGap.TestCost
import all PowerGap.ProbeCell
import all PowerGap.TraceFit
import all PowerGap.RawFit
import all PowerGap.TraceCost
import all PowerGap.SampleDrop
import all PowerGap.SampleCover
import all PowerGap.NoSample
import all PowerGap.ProductBasis
import all PowerGap.ProductAction
import all PowerGap.SliceAction
import all PowerGap.FlatHarmonic
import all PowerGap.Energy
import all PowerGap.Rayleigh
import all PowerGap.Exceptional
import all PowerGap.CaptureCost
import all PowerGap.ProjectionCapture
import all PowerGap.FirstMap
import all PowerGap.Peel
import all PowerGap.Spread
import all PowerGap.ReturnSmall
import all PowerGap.OneRemoval
import all PowerGap.ManyRemovals
import all PowerGap.ScalarBasis
import all PowerGap.SlotInsert
import all PowerGap.SlotAction
import all PowerGap.SlotTest
import all PowerGap.PairAssembly
import all PowerGap.PairSpace
import all PowerGap.PairResolution
import all PowerGap.RegroupSlot
import all PowerGap.SlotProjection
import all PowerGap.PairMove
import all PowerGap.MomentBudget
import all PowerGap.PartialMotion
import all PowerGap.ProductMean
import all PowerGap.DesignCost
import all PowerGap.MomentLaw
import all PowerGap.SymLaw
import all PowerGap.Design
import all PowerGap.DesignBlock
import all PowerGap.CayleyStep
import all PowerGap.PolyTest
import all PowerGap.FirstOrder
import all PowerGap.PolyMean
import all PowerGap.RealTrace
import all PowerGap.MatrixTest
import all PowerGap.WordTest
import all PowerGap.OrbitTest
import all PowerGap.AlternatingWord
import all PowerGap.WeightedDerivative
import all PowerGap.TraceWeight
import all PowerGap.LoopTest
import all PowerGap.RankSkew
import all PowerGap.SkewSum
import all PowerGap.SmallProjection
import all PowerGap.ScalarAverage
import all PowerGap.ProjectedSkew
import all PowerGap.TracePair
import all PowerGap.Casimir
import all PowerGap.TraceResidual
import all PowerGap.SkewExpect
import all PowerGap.MeanSquare
import all PowerGap.LoopFirst
import all PowerGap.FirstMoment
import all PowerGap.TraceSample
import all PowerGap.MomentSizes
import all PowerGap.JointSample
import all PowerGap.ComplexTrace
import all PowerGap.TraceDisk
import all PowerGap.TraceExpand
import all PowerGap.LoopEquation
import all PowerGap.ConjugateMoments
import all PowerGap.MomentSeries
import all PowerGap.MomentInduction
import all PowerGap.FirstPowers
import all PowerGap.CommutatorGrid
import all PowerGap.CommutatorStep
import all PowerGap.DesignSteps
import all PowerGap.BiasLoss
import all PowerGap.BiasBudget
import all PowerGap.BiasedWord
import all PowerGap.TraceCap
import all PowerGap.CapOverlap
import all PowerGap.SphericalCode
import all PowerGap.CodePrice
import all PowerGap.AngleCluster
import all PowerGap.NormalizedFrame
import all PowerGap.SingularCut
import all PowerGap.RectangularFactors
import all PowerGap.FactorPrice
import all PowerGap.NearScalar
import all PowerGap.ScalarCluster
import all PowerGap.AdTrace
import all PowerGap.AdMoment
import all PowerGap.AdAverage
import all PowerGap.SparseAd
import all PowerGap.AverageMotion
import all PowerGap.AlmostFixedCount
import all PowerGap.RotationDistance
import all PowerGap.RotationNets
import all PowerGap.LengthScales
import all PowerGap.NetScales
import all PowerGap.CoverMargin
import all PowerGap.NetPlateau
import all PowerGap.LargeOrbit
import all PowerGap.RestrictedTrace
import all PowerGap.PlaneAverage
import all PowerGap.MeanSelection
import all PowerGap.PartOrbit
import all PowerGap.CountingBlock
import all PowerGap.TestMargins
import all PowerGap.ResidualTest
import all PowerGap.SuccessiveTests
import all PowerGap.AdaptiveCount
import all PowerGap.BasisAverage
import all PowerGap.DirectionalTest
import all PowerGap.LiftTest
import all PowerGap.WeakObstruction
import all PowerGap.WeakScale
import all PowerGap.WeakLength
import all PowerGap.WeakLaw
import all PowerGap.GaussianPeak
import all PowerGap.PeakCount
import all PowerGap.GaussianReach
import all PowerGap.TruncatedAxis
import all PowerGap.Transverse
import all PowerGap.RadialMargin
import all PowerGap.MeanHit
import all PowerGap.AverageLoss
import all PowerGap.LossTarget
import all PowerGap.ExponentialLaw
import all PowerGap.LogPotential
import all PowerGap.TiltMotion
import all PowerGap.Dyad
import all PowerGap.Utility
import all PowerGap.UtilityOrder
import all PowerGap.ClippedReward
import all PowerGap.Cooling
import all PowerGap.RandomPotential
import all PowerGap.BasisMeans
import all PowerGap.OutputIntegral
import all PowerGap.MeanPenalty
import all PowerGap.GaussianScale
import all PowerGap.OrthoIsotropy
import all PowerGap.PenaltyShape
import all PowerGap.ResidualMoment
import all PowerGap.Covariance
import all PowerGap.CovarianceBound
import all PowerGap.Temperature
import all PowerGap.UtilityWeight
import all PowerGap.TiltRotation
import all PowerGap.RotatedMean
import all PowerGap.PenaltyRotation
import all PowerGap.WeakCaptureCost
import all PowerGap.WeakCapture
import all PowerGap.WeakMedian
import all PowerGap.FewLarge
import all PowerGap.ResidualCut
import all PowerGap.ProjectedField
import all PowerGap.OneInput
import all PowerGap.ScalarMoment
import all PowerGap.ScalarBounds
import all PowerGap.SelectedMoment
import all PowerGap.GaussianPairs
import all PowerGap.GaussianMix
import all PowerGap.GaussianFour
import all PowerGap.WickIdentity
import all PowerGap.FirstAbsolute
import all PowerGap.TiltDeviation
import all PowerGap.GaussianDeviation
import all PowerGap.GaussianIncrease
import all PowerGap.LengthDeficit
import all PowerGap.ForcedEnergy
import all PowerGap.PlaneMotion
import all PowerGap.SpinScore
import all PowerGap.ScoreCost
import all PowerGap.QuarterTurn
import all PowerGap.RotationVariance
import all PowerGap.SkewMotion
import all PowerGap.SkewEstimate
import all PowerGap.RadiusVariation
import all PowerGap.LinearProbe
import all PowerGap.ProbeClip
import all PowerGap.ProbeBudget
import all PowerGap.SkewSmall
import all PowerGap.ProbeFourth
import all PowerGap.ProbeError
import all PowerGap.SmallProbe
import all PowerGap.ProbeParts
import all PowerGap.ScalarProbeFit
import all PowerGap.ApproximateProbe
import all PowerGap.FixedProbe
import all PowerGap.MixedForm
import all PowerGap.MixedMotion
import all PowerGap.MixedSize
import all PowerGap.UpperWitness
import all PowerGap.MixedBudget
import all PowerGap.MixedCell
import all PowerGap.MixedBound
import all PowerGap.QuadraticField
import all PowerGap.PairCoefficients
import all PowerGap.QuadraticRecovery
import all PowerGap.QuadraticSquare
import all PowerGap.QuadraticBessel
import all PowerGap.GramArray
import all PowerGap.GramSeries
import all PowerGap.GramBounds
import all PowerGap.StackedSeries
import all PowerGap.DoubleSeries
import all PowerGap.QuadraticCopies
import all PowerGap.DecoupleQuadratic
import all PowerGap.QuadraticCriterion
import all PowerGap.SingletonBound
import all PowerGap.MixedEntries
import all PowerGap.SecondDegree
import all PowerGap.TranslateGaussian
import all PowerGap.SymmetricWeight
import all PowerGap.ShiftApproximation
import all PowerGap.EvenShift
import all PowerGap.QuadraticTranslation
import all PowerGap.AverageExpansion
import all PowerGap.SquareField
import all PowerGap.HigherPart
import all PowerGap.OrthogonalTests
import all PowerGap.GaussianKernel
import all PowerGap.SecondRegression
import all PowerGap.CorrelationSplit
import all PowerGap.SmallCorrelation
import all PowerGap.GaussianPairLaw
import all PowerGap.CommonGaussian
import all PowerGap.NoiseSquare
import all PowerGap.FourthBootstrap
import all PowerGap.FourthRemainder
import all PowerGap.EvenField
import all PowerGap.GaussianMatrix
import all PowerGap.SignSums
import all PowerGap.SignDirections
import all PowerGap.VectorAverage
import all PowerGap.SignedVariance
import all PowerGap.PickSample
import all PowerGap.EmpiricalField
import all PowerGap.SampleLower
import all PowerGap.TestMotion
import all PowerGap.AdjointSample
import all PowerGap.RecordedControl
import all PowerGap.ControlPrice
import all PowerGap.SamplePrice
import all PowerGap.RotationTheorem
import all PowerGap.Fractional
import all PowerGap.TightRound
import all PowerGap.FractionalExchange
import all PowerGap.DimensionTransfer
import all PowerGap.ExactPacking
import all PowerGap.SymmetricCode
import all PowerGap.GramCode
import all PowerGap.OneSidedCode
import all PowerGap.SymmetricCost
import all PowerGap.PowerCode
import all PowerGap.DensityBudget
import all PowerGap.LinearCode
import all PowerGap.ProbeTail
import all PowerGap.WeightedQuadratic
import all PowerGap.EnergyVariance
import all PowerGap.CappedLoss
import all PowerGap.RadialField
import all PowerGap.CappedCut
import all PowerGap.ProjectedProbe
import all PowerGap.SingleRecord
import all PowerGap.BalancedBasis
import all PowerGap.PeakVector
import all PowerGap.AsymmetricMoment
import all PowerGap.MixedProduct
import all PowerGap.MixedDesign
import all PowerGap.ThirdBias
import all PowerGap.WeightedRows
import all PowerGap.RotationJet
import all PowerGap.JetSeparation
import all PowerGap.JetTable
import all PowerGap.AdPolynomial
import all PowerGap.AdResidual
import all PowerGap.ProjectedBessel
import all PowerGap.FieldLine
import all PowerGap.FieldOrthogonal
import all PowerGap.FieldReflection
import all PowerGap.ManyLines
import all PowerGap.LineGrid
import all PowerGap.CrossSlots
import all PowerGap.CrossGrid
import all PowerGap.FieldColumn
import all PowerGap.ColumnRecord
import all PowerGap.ColumnControl
import all PowerGap.SpanResidual
import all PowerGap.LocalRigidity
import all PowerGap.CellRefinement
import all PowerGap.JetSizes
import all PowerGap.JetRoom
import all PowerGap.GraphVolume
import all PowerGap.GraphSpectrum
import all PowerGap.GraphDecay
import all PowerGap.JointPowers
import all PowerGap.WedgeBudget
import all PowerGap.JointCluster
import all PowerGap.ScalarDeviation
import all PowerGap.PhaseCluster
import all PowerGap.TraceAlternative
import all PowerGap.SplitPrice
import all PowerGap.BlockScale
import all PowerGap.ResidualSquare
import all PowerGap.EnergySpread
import all PowerGap.RowContraction
import all PowerGap.PaddedEnergy
import all PowerGap.JointEnergy
import all PowerGap.RowLifting
import all PowerGap.RowSchur
import all PowerGap.PaddedMotion
import all PowerGap.RowMotion
import all PowerGap.PaddedBudget
import all PowerGap.RestrictedField
import all PowerGap.RestrictedDegree
import all PowerGap.RestrictedVariance
import all PowerGap.ResidualRank
import all PowerGap.RestrictedLower
import all PowerGap.ResidualGeometry
import all PowerGap.CapturedNorm
import all PowerGap.TrialTest
import all PowerGap.ResidualMotion
import all PowerGap.Recovery
import all PowerGap.RecoveryStep
import all PowerGap.FourSamples
import all PowerGap.PathBudget
import all PowerGap.PathEstimate
import all PowerGap.PairBranch
import all PowerGap.BranchMotion
import all PowerGap.PathMotion
import all PowerGap.PathTransfer
import all PowerGap.RotationMean
import all PowerGap.MixedMean
import all PowerGap.RoundedMean
import all PowerGap.HeavyFibre
import all PowerGap.PairMatching
import all PowerGap.MeanAscent
import all PowerGap.MiddleLetter
import all PowerGap.MeanVariance
import all PowerGap.AlphabetSpread
import all PowerGap.MeanPacking
import all PowerGap.ScoreCeiling
import all PowerGap.ScoreOdds
import all PowerGap.AscentPrecision
import all PowerGap.DesignAscent
import all PowerGap.AscentCost
import all PowerGap.ScoreIteration
import all PowerGap.OrbitExclusion
import all PowerGap.ScaledRoom
import all PowerGap.LimitedPacking
import all PowerGap.PackingStep
import all PowerGap.PackingScale
import all PowerGap.PackingIteration
import all PowerGap.PackingUpgrade
import all PowerGap.LimitedExpansion
import all PowerGap.FiniteSampler
import all PowerGap.IndependentBatch
import all PowerGap.CenteredSum
import all PowerGap.GramStep
import all PowerGap.GramBound
import all PowerGap.ProductError
import all PowerGap.AccumulatedError
import all PowerGap.UniformSample
import all PowerGap.FibreScore
import all PowerGap.ScoreChoice
import all PowerGap.LinearSample
import all PowerGap.ScoreEstimate
import all PowerGap.SampleSelection
import all PowerGap.PackingRecords
import all PowerGap.SignedConjugation
import all PowerGap.DefectOperator
import all PowerGap.LinearMixing
import all PowerGap.SignedDrift
import all PowerGap.SignedNoise
import all PowerGap.SignedError
import all PowerGap.SampleWords
import all PowerGap.ShellAmplification
import all PowerGap.DoublingShell
import all PowerGap.LiftPacking
import all PowerGap.DrawCount
import all PowerGap.ShellCost
import all PowerGap.CoarseLetters
import all PowerGap.CoarseCeiling
import all PowerGap.PositiveRows
import all PowerGap.WeightedFrame
import all PowerGap.ScoreRows
import all PowerGap.KernelRows
import all PowerGap.ProjectionRows
import all PowerGap.KernelCost
import all PowerGap.PhaseDiameter
import all PowerGap.PhaseCell
import all PowerGap.GraphRows
import all PowerGap.GraphCluster
import all PowerGap.OrbitRestart
import all PowerGap.RestartBudget
import all PowerGap.FirstAscent
import all PowerGap.RestartLength
import all PowerGap.SecondAscent
import all PowerGap.TwoAscents
import all PowerGap.RatioMinimal
import all PowerGap.RatioRestart
import all PowerGap.RatioModel
import all PowerGap.RatioScales
import all PowerGap.RatioSplit
import all PowerGap.RatioBridge
import all PowerGap.RatioSeries
import all PowerGap.RatioRank
import all PowerGap.RatioOverlap
import all PowerGap.RatioMotion
import all PowerGap.RatioPairs
import all PowerGap.RatioWave
import all PowerGap.RatioRamp
import all PowerGap.RatioAverage
import all PowerGap.RatioSource
import all PowerGap.RatioTests
import all PowerGap.RatioCharges
import all PowerGap.RatioRead
import all PowerGap.RatioSignals
import all PowerGap.RatioShift
import all PowerGap.RatioPeak
import all PowerGap.RatioBulk
import all PowerGap.RatioTrace
import all PowerGap.RatioResidual
import all PowerGap.RatioRetain
import all PowerGap.RatioCut
import all PowerGap.RatioNormal
import all PowerGap.RatioTower
import all PowerGap.RatioFrame
import all PowerGap.RatioAngles
import all PowerGap.RatioSeparated
import all PowerGap.RatioCell
import all PowerGap.RatioCoordinates
import all PowerGap.RatioNets
import all PowerGap.RatioPad
import all PowerGap.RatioKernel
import all PowerGap.RatioQuotient
import all PowerGap.RatioThrough
import all PowerGap.RatioAlternative
import all PowerGap.RatioParameters
import all PowerGap.RatioCharge
import all PowerGap.RatioPolynomial
import all PowerGap.RatioTraceCost
import all PowerGap.RatioRadius
import all PowerGap.RatioDepth
import all PowerGap.RatioRestartCost
import all PowerGap.RatioTime
import all PowerGap.RatioScoreCost
import all PowerGap.RatioWindow
import all PowerGap.RatioEstimate
import all PowerGap.RatioGeometric
import all PowerGap.RatioExact
import all PowerGap.RatioSquare
import all PowerGap.RatioRankBound
import all PowerGap.RatioRadii
import all PowerGap.RatioTrim
import all PowerGap.RatioUniform
import all PowerGap.RatioUniverse
import all PowerGap.RatioCertificate
import all PowerGap.RatioCertified
import all PowerGap.RatioCosets
import all PowerGap.RatioCover
import all PowerGap.RatioDiameter
import all PowerGap.RatioBallReturn
import all PowerGap.RatioOrderRoom
import all PowerGap.RatioOrderScale
import all PowerGap.RatioOrderInduction
import all PowerGap.RatioOrderRange
import all PowerGap.RatioOrderLarge
import all PowerGap.RatioOrderUniform
import all PowerGap.RatioComplete
import all PowerGap.RatioRemark
import all PowerGap.RatioBetween
import all PowerGap.RatioDiameterConsequences
import all PowerGap.PositiveSum
import all PowerGap.RepeatedSlots
import all PowerGap.TripleSum
import all PowerGap.OverlapSum
import all PowerGap.SlotExchange
import all PowerGap.LiftMarginal
import all PowerGap.RawAction
import all PowerGap.FlippedNorm
import all PowerGap.BlockReframe
import all PowerGap.TransposeBlocks
import all PowerGap.TwoSlots
import all PowerGap.ThreeSlots
import all PowerGap.BlockPurity
import all PowerGap.BlockProducts
import all PowerGap.SlotPairs
import all PowerGap.TotalPurity
import all PowerGap.OrderSum
import all PowerGap.OrderVariance
import all PowerGap.LowOrders
import all PowerGap.PairedErrors
import all PowerGap.SamplingScale
import all PowerGap.SkewMass
import all PowerGap.SkewProduct
import all PowerGap.CollectedLoop
import all PowerGap.SharpTrace
import all PowerGap.SkewSample
import all PowerGap.OffBlock
import all PowerGap.SquareRecord
import all PowerGap.AnchoredCover
import all PowerGap.FourParts
import all PowerGap.CommonCut
import all PowerGap.MixedCauchy
import all PowerGap.ContractEnergy
import all PowerGap.CrossGram
import all PowerGap.CrossExpansion
import all PowerGap.CrossedBlocks
import all PowerGap.MeetingPairs
import all PowerGap.PartialOverlap
import all PowerGap.NeighborBound
import all PowerGap.SharpPurity
import all PowerGap.LateSelection
import all PowerGap.LateSlack
import all PowerGap.LatePacking
import all PowerGap.FixedScales
import all PowerGap.LateIndex
import all PowerGap.LateBudget
import all PowerGap.SharpLists
import all PowerGap.TurnProjection
import all PowerGap.MovingProjection
import all PowerGap.ProjectionRetention
import all PowerGap.ProjectionError
import all PowerGap.ProjectionMean
import all PowerGap.RetentionRate
import all PowerGap.ProjectionStep
import all PowerGap.TurnLength
import all PowerGap.TurnTolerance
import all PowerGap.TurnLaw
import all PowerGap.RetentionBudget
import all PowerGap.ArrayWords
import all PowerGap.TurnArray
import all PowerGap.RotatedCell
import all PowerGap.TurnCut
import all PowerGap.FineMovement
import all PowerGap.ProjectionProduct
import all PowerGap.TurnSpectrum
import all PowerGap.TurnCover
import all PowerGap.TurnPrice
import all PowerGap.ShieldedRule
import all PowerGap.ShieldedSample
import all PowerGap.ScalarEntry
import all PowerGap.ScreenPair
import all PowerGap.RowRoom
import all PowerGap.LocalRecursion
import all PowerGap.LocalPowers
import all PowerGap.ScreenTerm
import all PowerGap.ScreenRow
import all PowerGap.ScreenRead
import all PowerGap.ShieldedJoint
import all PowerGap.ScreenBudget
import all PowerGap.ScreenDesign
import all PowerGap.FiberUpdate
import all PowerGap.FiberGram
import all PowerGap.CrossInsert
import all PowerGap.GroupedEnergy
import all PowerGap.ProtectedSpread
import all PowerGap.SlotEnergy
import all PowerGap.SlotRank
import all PowerGap.SafeInserts
import all PowerGap.FourSlots
import all PowerGap.FourCap
import all PowerGap.BisectSigns
import all PowerGap.BalancedPieces
import all PowerGap.QuarticTest
import all PowerGap.DisjointQuartets
import all PowerGap.QuarticSum
import all PowerGap.QuarticPurity
import all PowerGap.SlotTriples
import all PowerGap.TriplePurity
import all PowerGap.QuarticRemainder
import all PowerGap.QuarticVariance
import all PowerGap.QuarticLists
import all PowerGap.QuarticScale
import all PowerGap.CornerSquare
import all PowerGap.CornerProjection
import all PowerGap.EdgeMoment
import all PowerGap.EdgeMass
import all PowerGap.LineKernel
import all PowerGap.ClearCorner
import all PowerGap.EdgeRead
import all PowerGap.LineRead
import all PowerGap.JointSeparation
import all PowerGap.ScaledOverlap
import all PowerGap.RankAllowance
import all PowerGap.Paint
import all PowerGap.FiveSlots
import all PowerGap.PaintVariance
import all PowerGap.FiveCap
import all PowerGap.FifthProduct
import all PowerGap.PaintEnergy
import all PowerGap.PaintPair
import all PowerGap.PaintProduct
import all PowerGap.PaintSum
import all PowerGap.PaintPurity
import all PowerGap.SlotQuadruples
import all PowerGap.QuadruplePurity
import all PowerGap.FifthRemainder
import all PowerGap.FifthVariance
import all PowerGap.FifthLists
import all PowerGap.FifthScale
import all PowerGap.DoubleMeeting
import all PowerGap.OverlapClasses
import all PowerGap.ClassBound
import all PowerGap.TripleIntersections
import all PowerGap.TripleScale
import all PowerGap.TripleLists
import all PowerGap.TripleTerms
import all PowerGap.SkewCoefficient
import all PowerGap.JoinedWeight
import all PowerGap.JoinedTrace
import all PowerGap.JoinedPowers
import all PowerGap.JoinedLoop
import all PowerGap.JoinedSum
import all PowerGap.JoinedRule
import all PowerGap.JoinedSample
import all PowerGap.SeparateLists
import all PowerGap.RowWeight
import all PowerGap.EndWeight
import all PowerGap.WeightedReverse
import all PowerGap.FiveWeighted
import all PowerGap.PairFrame
import all PowerGap.PositiveEnergy
import all PowerGap.CommonAction
import all PowerGap.CommonBound
import all PowerGap.PairIncidence
import all PowerGap.IncidentSquare
import all PowerGap.PairCovariance
import all PowerGap.IncidentPurity
import all PowerGap.IncidentLists
import all PowerGap.IncidentTerms
import all PowerGap.ExchangeUnion
import all PowerGap.SlotComposition
import all PowerGap.SlotAdjoints
import all PowerGap.SuffixBound
import all PowerGap.SuffixSum
import all PowerGap.DisjointProduct
import all PowerGap.SevenColors
import all PowerGap.SevenBalance
import all PowerGap.SevenProduct
import all PowerGap.SevenPurity
import all PowerGap.CutSets
import all PowerGap.DegreePurity
import all PowerGap.SixthRemainder
import all PowerGap.SixthVariance
import all PowerGap.SixthLists
import all PowerGap.SixthTerms
import all PowerGap.SparseProduct
import all PowerGap.SparseBalance
import all PowerGap.SparseSum
import all PowerGap.CommonTwo
import all PowerGap.SparseCovariance
import all PowerGap.SparsePurity
import all PowerGap.SeventhRemainder
import all PowerGap.SeventhVariance
import all PowerGap.SparseEstimates
import all PowerGap.SeventhLists
import all PowerGap.SeventhTerms
import all PowerGap.RowTrace
import all PowerGap.SpanPrice
import all PowerGap.CodeTrace
import all PowerGap.SpectralLift
import all PowerGap.SpectralPower
import all PowerGap.DeterminantRows
import all PowerGap.SpectralMinor
import all PowerGap.SpectralDegree
import all PowerGap.ChebyshevSlope
import all PowerGap.SlopeBound
import all PowerGap.CosineDegree
import all PowerGap.SlopeDegree
import all PowerGap.PowerFilter
import all PowerGap.PeakProduct
import all PowerGap.PeakDecay
import all PowerGap.CosineOperator
import all PowerGap.CoordinateRows
import all PowerGap.AngleFilter
import all PowerGap.PowerSieve
import all PowerGap.FilterCode
import all PowerGap.SpectralSpread
import all PowerGap.MixedDiagonal
import all PowerGap.AngleSpread
import all PowerGap.AngleSeparation
import all PowerGap.PhaseLift
import all PowerGap.PhasePath
import all PowerGap.PhaseAverage
import all PowerGap.RealPhase
import all PowerGap.PowerPhase
import all PowerGap.ScalarPhase
import all PowerGap.TwistAverage
import all PowerGap.TwistUnitary
import all PowerGap.ScalarMean
import all PowerGap.FlatMean
import all PowerGap.FrameExceptions
import all PowerGap.EigenCluster
import all PowerGap.ResonanceKill
import all PowerGap.FlatFactors
import all PowerGap.EarlyWords
import all PowerGap.FineRectangles
import all PowerGap.FlatCover
import all PowerGap.EarlyOrbit
import all PowerGap.EarlyCluster
import all PowerGap.FilterExpense
import all PowerGap.FilterCard
import all PowerGap.SieveScales
import all PowerGap.EarlyBounds
import all PowerGap.OpeningWord
import all PowerGap.OpeningFamily
import all PowerGap.FixedRange
import all PowerGap.FixedUnit
import all PowerGap.FixedImages
import all PowerGap.ThinImages
import all PowerGap.OpeningMass
import all PowerGap.OpeningCuts
import all PowerGap.OpeningSafe
import all PowerGap.OpeningWindow
import all PowerGap.OpeningScores
import all PowerGap.OpeningConflict
import all PowerGap.OpeningOrbit
import all PowerGap.AdaptiveSquare
import all PowerGap.AdaptiveBudget
import all PowerGap.AdaptiveStop
import all PowerGap.OpeningSpan
import all PowerGap.AdaptiveWord
import all PowerGap.OpeningAscent
import all PowerGap.WideShell
import all PowerGap.WideWords
import all PowerGap.SieveLevels
import all PowerGap.GapFilter
import all PowerGap.GapRank
import all PowerGap.GapImages
import all PowerGap.GapSpan
import all PowerGap.GapCosts
import all PowerGap.GapWindow
import all PowerGap.GapBudget
import all PowerGap.GapConflict
import all PowerGap.GapLength
import all PowerGap.GapWord
import all PowerGap.GapStep
import all PowerGap.SimultaneousSample
import all PowerGap.IndexTests
import all PowerGap.UniversalTuples
import all PowerGap.SeparatedParts
import all PowerGap.CircleSums
import all PowerGap.CircleDeficit
import all PowerGap.CircleAnchor
import all PowerGap.OrderTuple
import all PowerGap.SampledOrder
import all PowerGap.CircleBins
import all PowerGap.OrderCenters
import all PowerGap.CircleKernel
import all PowerGap.TupleKernel
import all PowerGap.KernelInverse
import all PowerGap.OrderInterpolator
import all PowerGap.InterpolationPrice
import all PowerGap.OrderProduct
import all PowerGap.OrderDetector
import all PowerGap.LaurentWords
import all PowerGap.ComplexRows
import all PowerGap.WordDegree
import all PowerGap.ProductDegree
import all PowerGap.PermutationIdentity
import all PowerGap.PowerSums
import all PowerGap.SymmetricDegree
import all PowerGap.JointAxes
import all PowerGap.SineOperator
import all PowerGap.ComplexAxes
import all PowerGap.PhaseList
import all PowerGap.RealPhases
import all PowerGap.TraceRows
import all PowerGap.ResonantList
import all PowerGap.OrderScreen
import all PowerGap.ScreenRank
import all PowerGap.OrderEntropy
import all PowerGap.ScreenCosts
import all PowerGap.ScreenExistence
import all PowerGap.ScreenCard
import all PowerGap.DivisorFactors
import all PowerGap.DivisorBound
import all PowerGap.GcdCost
import all PowerGap.WeightedGcd
import all PowerGap.ClippedOrder
import all PowerGap.MaxPower
import all PowerGap.ScoreRoom
import all PowerGap.StablePowers
import all PowerGap.BalancedTrace
import all PowerGap.BalancedAdjoint
import all PowerGap.WeightedWord
import all PowerGap.RootFactors
import all PowerGap.RootBand
import all PowerGap.RootBands
import all PowerGap.RootPrice
import all PowerGap.RootGcd
import all PowerGap.RootAverage
import all PowerGap.TraceClip
import all PowerGap.FourthTrace
import all PowerGap.TwinMass
import all PowerGap.TwinRows
import all PowerGap.TwinOuter
import all PowerGap.TwinInner
import all PowerGap.TwinBound
import all PowerGap.TwinDistance
import all PowerGap.TwinKernel
import all PowerGap.TwinShift
import all PowerGap.TwinSlices
import all PowerGap.TwinRotate
import all PowerGap.TwinPeel
import all PowerGap.TwinPurity
import all PowerGap.TwinVariance
import all PowerGap.TwinCost
import all PowerGap.TwinLists
import all PowerGap.AdaptiveOrder
import all PowerGap.DivisorScale
import all PowerGap.RemovalBudget
import all PowerGap.SamplingBands
import all PowerGap.AdjustedSample
import all PowerGap.BracketLaw
import all PowerGap.ChangingBrackets
import all PowerGap.CheapScreen
import all PowerGap.CommonBudget
import all PowerGap.CommonGuard
import all PowerGap.CoreAverage
import all PowerGap.CoreCluster
import all PowerGap.CoreCover
import all PowerGap.CoreEstimate
import all PowerGap.CoreFee
import all PowerGap.CoreMidpoint
import all PowerGap.CoreNear
import all PowerGap.CoreSides
import all PowerGap.CoreSteps
import all PowerGap.CoreTrace
import all PowerGap.CoreWords
import all PowerGap.EarlyDrop
import all PowerGap.EarlyRepeat
import all PowerGap.EntryBudget
import all PowerGap.EvaluationWeights
import all PowerGap.FieldSquareRecord
import all PowerGap.FineColumns
import all PowerGap.FitArithmetic
import all PowerGap.FittedCost
import all PowerGap.FittedCut
import all PowerGap.FittedScale
import all PowerGap.FittedVariance
import all PowerGap.FixedCover
import all PowerGap.FixedFee
import all PowerGap.FixedOrbit
import all PowerGap.FixedWindow
import all PowerGap.LongPeel
import all PowerGap.LongPurity
import all PowerGap.MixedEntry
import all PowerGap.MixedWitness
import all PowerGap.OffLineCorrelation
import all PowerGap.OffLineFourth
import all PowerGap.PairGuard
import all PowerGap.PulseArithmetic
import all PowerGap.PulseBudget
import all PowerGap.PulseCommutator
import all PowerGap.PulseConstants
import all PowerGap.PulseControl
import all PowerGap.PulseDigits
import all PowerGap.PulseIteration
import all PowerGap.PulseLength
import all PowerGap.PulseMargins
import all PowerGap.PulseMatrix
import all PowerGap.PulsePacking
import all PowerGap.ReflectedEntry
import all PowerGap.SquareCount
import all PowerGap.SquareRefinement
import all PowerGap.StableRadii
import all PowerGap.TurnBands
import all PowerGap.TwinPropagation
import all PowerGap.DiscAbel
import all PowerGap.DiscAdvance
import all PowerGap.DiscBisect
import all PowerGap.DiscBlocks
import all PowerGap.DiscCharge
import all PowerGap.DiscClean
import all PowerGap.DiscComplex
import all PowerGap.DiscCoordinates
import all PowerGap.DiscCorrection
import all PowerGap.DiscDebit
import all PowerGap.DiscDifference
import all PowerGap.DiscDominate
import all PowerGap.DiscEnergy
import all PowerGap.DiscFactors
import all PowerGap.DiscGood
import all PowerGap.DiscGram
import all PowerGap.DiscGrid
import all PowerGap.DiscHigh
import all PowerGap.DiscInterval
import all PowerGap.DiscLast
import all PowerGap.DiscLeft
import all PowerGap.DiscMaximal
import all PowerGap.DiscOrders
import all PowerGap.DiscPairs
import all PowerGap.DiscParseval
import all PowerGap.DiscPhases
import all PowerGap.DiscPowers
import all PowerGap.DiscRadial
import all PowerGap.DiscRadius
import all PowerGap.DiscRegular
import all PowerGap.DiscRight
import all PowerGap.DiscRows
import all PowerGap.DiscScreen
import all PowerGap.DiscShift
import all PowerGap.DiscSignal
import all PowerGap.DiscTravel
import all PowerGap.DiscTriangle
import all PowerGap.DiscUniform
import all PowerGap.DiscVectors
import all PowerGap.DiscWindow
import all PowerGap.DiscWords
import all PowerGap.GramAcross
import all PowerGap.GramAggregate
import all PowerGap.GramApprox
import all PowerGap.GramAxes
import all PowerGap.GramBessel
import all PowerGap.GramBranch
import all PowerGap.GramBulk
import all PowerGap.GramCeiling
import all PowerGap.GramClose
import all PowerGap.GramColours
import all PowerGap.GramControl
import all PowerGap.GramCovariance
import all PowerGap.GramCut
import all PowerGap.GramCutoff
import all PowerGap.GramDisplacement
import all PowerGap.GramDistance
import all PowerGap.GramDown
import all PowerGap.GramDual
import all PowerGap.GramDust
import all PowerGap.GramEnergy
import all PowerGap.GramEntries
import all PowerGap.GramFee
import all PowerGap.GramFlat
import all PowerGap.GramFlow
import all PowerGap.GramFrame
import all PowerGap.GramFront
import all PowerGap.GramHarmonic
import all PowerGap.GramHide
import all PowerGap.GramIncluded
import all PowerGap.GramIndexed
import all PowerGap.GramLedger
import all PowerGap.GramLine
import all PowerGap.GramLinks
import all PowerGap.GramList
import all PowerGap.GramMarked
import all PowerGap.GramMirror
import all PowerGap.GramOne
import all PowerGap.GramOperate
import all PowerGap.GramOption
import all PowerGap.GramOptionTrace
import all PowerGap.GramOutput
import all PowerGap.GramOverlap
import all PowerGap.GramOwed
import all PowerGap.GramPeel
import all PowerGap.GramRank
import all PowerGap.GramRepeat
import all PowerGap.GramRow
import all PowerGap.GramRule
import all PowerGap.GramSchedule
import all PowerGap.GramShadow
import all PowerGap.GramShorten
import all PowerGap.GramTail
import all PowerGap.GramTarget
import all PowerGap.GramTests
import all PowerGap.GramThread
import all PowerGap.GramTrace
import all PowerGap.GramTrim
import all PowerGap.GramTurn
import all PowerGap.GramTwo
import all PowerGap.GramUnmarked
import all PowerGap.GramVacant
import all PowerGap.GramVector
import all PowerGap.GramWeight
import all PowerGap.GramWithin
import all PowerGap.RayConflict
import all PowerGap.RayErrors
import all PowerGap.RayMass
import all PowerGap.RayMiddle
import all PowerGap.RayMoment
import all PowerGap.RayOperator
import all PowerGap.RayPath
import all PowerGap.RayRounded
import all PowerGap.RayScore
import all PowerGap.RaySeed
import all PowerGap.RayTrial
import all PowerGap.ScreenedPiece
import all PowerGap.StairAmplify
import all PowerGap.StairLength
import all PowerGap.StairLetters
import all PowerGap.StairPacking
import all PowerGap.StairShell
import all PowerGap.TwiceFee
import all PowerGap.TwiceFlat
import all PowerGap.TwiceInserts
import all PowerGap.TwiceReturn
import all PowerGap.TwiceSmall
import all PowerGap.TwiceSpread
import all PowerGap.WalshCell
import all PowerGap.WalshCost
import all PowerGap.WalshFreeze
import all PowerGap.WalshGram
import all PowerGap.WalshMean
import all PowerGap.WalshPad
import all PowerGap.WalshPrice
import all PowerGap.WalshProbe
import all PowerGap.WalshSigns
import all PowerGap.WalshTags
import all PowerGap.SteadyFlow
import all PowerGap.SteadyLedger
import all PowerGap.SteadyMask
import all PowerGap.SteadyScalar
import all PowerGap.TierCost
import all PowerGap.TierCutoff
import all PowerGap.TierDrop
import all PowerGap.TierFit
import all PowerGap.TierGuard
import all PowerGap.TierInduction
import all PowerGap.TierLists
import all PowerGap.TierMain
import all PowerGap.TierRange
import all PowerGap.TierRemoval
import all PowerGap.TierRepeat
import all PowerGap.TierReturn
import all PowerGap.TierSchedule
import all PowerGap.TierSpace
import all PowerGap.TierStep
import all PowerGap.TierTail
import all PowerGap.TierTarget
import all PowerGap.TierTests
import all PowerGap.TierVariance
import all PowerGap.ArcAscent
import all PowerGap.ArcAverage
import all PowerGap.ArcBucket
import all PowerGap.ArcBudget
import all PowerGap.ArcFibres
import all PowerGap.ArcLabels
import all PowerGap.ArcMesh
import all PowerGap.ArcNet
import all PowerGap.ArcOrbit
import all PowerGap.ArcPath
import all PowerGap.ArcPowers
import all PowerGap.ArcPrecision
import all PowerGap.ArcRefine
import all PowerGap.ArcRep
import all PowerGap.ArcRestart
import all PowerGap.ArcSample
import all PowerGap.ArcSpan
import all PowerGap.ArcStep
import all PowerGap.ArcTrial
import all PowerGap.ArcWindow
import all PowerGap.ArcWords
import all PowerGap.CoreContraction
import all PowerGap.CornerCost
import all PowerGap.DiscArcCost
import all PowerGap.DiscArcTest
import all PowerGap.DiscBilinear
import all PowerGap.DiscChosen
import all PowerGap.DiscDual
import all PowerGap.DiscDyadic
import all PowerGap.DiscHankel
import all PowerGap.DiscQuadric
import all PowerGap.DiscSlopes
import all PowerGap.DiscSplitCost
import all PowerGap.DiscSweep
import all PowerGap.DiscTraceRate
import all PowerGap.KernelAction
import all PowerGap.KernelBase
import all PowerGap.KernelControl
import all PowerGap.KernelFlip
import all PowerGap.KernelLoss
import all PowerGap.KernelNear
import all PowerGap.KernelShift
import all PowerGap.KernelUniform
import all PowerGap.PairCell
import all PowerGap.PairConcentration
import all PowerGap.PairLists
import all PowerGap.PairMarginal
import all PowerGap.PairMass
import all PowerGap.PairPrecision
import all PowerGap.PairSeparation
import all PowerGap.PairSmallCost
import all PowerGap.PairWeight
import all PowerGap.SecondReady
import all PowerGap.StableAverage
import all PowerGap.StableCell
import all PowerGap.StableCommon
import all PowerGap.StableCover
import all PowerGap.StableCut
import all PowerGap.StableLetter
import all PowerGap.StablePrice
import all PowerGap.StableRefine
import all PowerGap.StableSquare
import all PowerGap.StableSum
import all PowerGap.StableTagged
import all PowerGap.StepAmplify
import all PowerGap.StepDefect
import all PowerGap.StepLocal
import all PowerGap.StepMix
import all PowerGap.StepRecord
import all PowerGap.StepRise
import all PowerGap.TrackedCorner
import all PowerGap.DiagonalCharge
import all PowerGap.DiagonalClose
import all PowerGap.DiagonalDust
import all PowerGap.DiagonalErased
import all PowerGap.DiagonalError
import all PowerGap.DiagonalEstimate
import all PowerGap.DiagonalLift
import all PowerGap.DiagonalMatrix
import all PowerGap.DiagonalNorm
import all PowerGap.DiagonalPiece
import all PowerGap.DiagonalRemoval
import all PowerGap.DiagonalRows
import all PowerGap.DiagonalSlice
import all PowerGap.DiagonalSum
import all PowerGap.DiagonalTail
import all PowerGap.DiagonalTests
import all PowerGap.DiagonalZero
import all PowerGap.DiscReturnCancel
import all PowerGap.DiscReturnCost
import all PowerGap.DiscReturnDisc
import all PowerGap.DiscReturnEnergy
import all PowerGap.DiscReturnHalfPlane
import all PowerGap.DiscReturnPhases
import all PowerGap.DiscReturnPoint
import all PowerGap.DiscReturnRadius
import all PowerGap.DiscReturnRenew
import all PowerGap.DiscReturnSet
import all PowerGap.DiscReturnShift
import all PowerGap.DiscReturnSize
import all PowerGap.DiscReturnStart
import all PowerGap.DiscReturnTail
import all PowerGap.DiscReturnTrim
import all PowerGap.DiscReturnWave
import all PowerGap.RankBlock
import all PowerGap.RankDepth
import all PowerGap.RankDescent
import all PowerGap.RankExpense
import all PowerGap.RankLength
import all PowerGap.RankPacking
import all PowerGap.RankSchedule
import all PowerGap.RankSelection
import all PowerGap.RankStages
import all PowerGap.RankStop
import all PowerGap.RankUpgrade
import all PowerGap.BinPrice
import all PowerGap.BinStability
import all PowerGap.BinTuples
import all PowerGap.RankLines
import all PowerGap.RectangleMass
import all PowerGap.RectanglePair
import all PowerGap.RectangleRecord
import all PowerGap.RobustParts
import all PowerGap.StairRamp
import all PowerGap.AbelianChild
import all PowerGap.AbelianCorner
import all PowerGap.AbelianEntropy
import all PowerGap.AbelianGram
import all PowerGap.AbelianMultiply
import all PowerGap.AbelianPolar
import all PowerGap.AbelianPrice
import all PowerGap.AbelianRigid
import all PowerGap.AbelianScale
import all PowerGap.LocalAlphabets
import all PowerGap.LocalAmbient
import all PowerGap.LocalBegin
import all PowerGap.LocalBlockActions
import all PowerGap.LocalBlockLast
import all PowerGap.LocalBlockMotion
import all PowerGap.LocalBlockWords
import all PowerGap.LocalBrackets
import all PowerGap.LocalBudget
import all PowerGap.LocalCalibrate
import all PowerGap.LocalCentral
import all PowerGap.LocalChoice
import all PowerGap.LocalChunkAll
import all PowerGap.LocalChunkBridge
import all PowerGap.LocalChunkCell
import all PowerGap.LocalChunkCoarse
import all PowerGap.LocalChunkDescend
import all PowerGap.LocalChunkFit
import all PowerGap.LocalChunkInduction
import all PowerGap.LocalChunkLift
import all PowerGap.LocalChunkLocalize
import all PowerGap.LocalChunkLoop
import all PowerGap.LocalChunkReduce
import all PowerGap.LocalChunkVolume
import all PowerGap.LocalChunkWindow
import all PowerGap.LocalCount
import all PowerGap.LocalDescent
import all PowerGap.LocalError
import all PowerGap.LocalExpand
import all PowerGap.LocalExponent
import all PowerGap.LocalFitAux
import all PowerGap.LocalFitCount
import all PowerGap.LocalFitLength
import all PowerGap.LocalFitUnits
import all PowerGap.LocalHypothesis
import all PowerGap.LocalLadder
import all PowerGap.LocalLedger
import all PowerGap.LocalLevels
import all PowerGap.LocalLog
import all PowerGap.LocalMarkAppend
import all PowerGap.LocalMarkPrefix
import all PowerGap.LocalMarkPrice
import all PowerGap.LocalMarkStop
import all PowerGap.LocalMeta
import all PowerGap.LocalMetric
import all PowerGap.LocalNet
import all PowerGap.LocalNumbers
import all PowerGap.LocalOrbits
import all PowerGap.LocalPacket
import all PowerGap.LocalPass
import all PowerGap.LocalPay
import all PowerGap.LocalPrior
import all PowerGap.LocalProbePower
import all PowerGap.LocalProbeSelect
import all PowerGap.LocalProbes
import all PowerGap.LocalQuadratic
import all PowerGap.LocalRates
import all PowerGap.LocalReach
import all PowerGap.LocalRefine
import all PowerGap.LocalSum
import all PowerGap.LocalThin
import all PowerGap.LocalTransfer
import all PowerGap.PlaneActive
import all PowerGap.PlaneBlend
import all PowerGap.PlaneBounds
import all PowerGap.PlaneCommon
import all PowerGap.PlaneConjugates
import all PowerGap.PlaneCut
import all PowerGap.PlaneFine
import all PowerGap.PlaneInduction
import all PowerGap.PlaneLetters
import all PowerGap.PlanePolar
import all PowerGap.PlaneRestrictions
import all PowerGap.PlaneSeparate
import all PowerGap.PlaneSwitch
import all PowerGap.PlaneTrace
import all PowerGap.PlaneWords
import all PowerGap.ProbeAction
import all PowerGap.ProbeBlend
import all PowerGap.ProbeConjugacy
import all PowerGap.ProbeDetect
import all PowerGap.ProbeList
import all PowerGap.ProbeSave
import all PowerGap.ProbeSeed
import all PowerGap.ProbeStep
import all PowerGap.SummandActions
import all PowerGap.SummandAdjust
import all PowerGap.SummandAgreement
import all PowerGap.SummandAlphabet
import all PowerGap.SummandAxes
import all PowerGap.SummandBudget
import all PowerGap.SummandCells
import all PowerGap.SummandChoice
import all PowerGap.SummandChunks
import all PowerGap.SummandColumns
import all PowerGap.SummandConcentration
import all PowerGap.SummandConflict
import all PowerGap.SummandControl
import all PowerGap.SummandCore
import all PowerGap.SummandCorrection
import all PowerGap.SummandDouble
import all PowerGap.SummandEnvelope
import all PowerGap.SummandEstimates
import all PowerGap.SummandGram
import all PowerGap.SummandHigh
import all PowerGap.SummandInside
import all PowerGap.SummandLengths
import all PowerGap.SummandMass
import all PowerGap.SummandMean
import all PowerGap.SummandNoStart
import all PowerGap.SummandOverlap
import all PowerGap.SummandPack
import all PowerGap.SummandPairs
import all PowerGap.SummandParameters
import all PowerGap.SummandPayment
import all PowerGap.SummandPhase
import all PowerGap.SummandPinch
import all PowerGap.SummandPinches
import all PowerGap.SummandPolar
import all PowerGap.SummandPopulation
import all PowerGap.SummandReflections
import all PowerGap.SummandReturn
import all PowerGap.SummandScale
import all PowerGap.SummandScattered
import all PowerGap.SummandTotal
import all PowerGap.SummandTrace
import all PowerGap.SummandWindow
import all PowerGap.SummandWords
import all PowerGap.SpreadAmplify
import all PowerGap.SpreadAverage
import all PowerGap.SpreadCover
import all PowerGap.SpreadEnergy
import all PowerGap.SpreadJump
import all PowerGap.SpreadLaw
import all PowerGap.SpreadLength
import all PowerGap.SpreadLetters
import all PowerGap.SpreadMirror
import all PowerGap.SpreadMix
import all PowerGap.SpreadNumbers
import all PowerGap.SpreadPeak
import all PowerGap.SpreadReady
import all PowerGap.SpreadRecord
import all PowerGap.SpreadRestart
import all PowerGap.SpreadRise
import all PowerGap.SpreadSmooth
import all PowerGap.SpreadTight
import all PowerGap.PaymentChoices
import all PowerGap.PilotPrelude
import all PowerGap.PowerCorrelation
import all PowerGap.PowerSummands
import all PowerGap.WindowPayments
import all PowerGap.GatherPair
import all PowerGap.KernelBudget
import all PowerGap.KernelLeaf
import all PowerGap.KernelPrice
import all PowerGap.KernelScales
import all PowerGap.KernelTree
import all PowerGap.KernelUnion
import all PowerGap.MixedTurn
import all PowerGap.OrthogonalRows
import all PowerGap.ProbeCommutators
import all PowerGap.RectangularTensor
import all PowerGap.SmallAverageRows
import all PowerGap.SmallInitial
import all PowerGap.SparseMean
import all PowerGap.SparsePlane
import all PowerGap.SparseProjection
import all PowerGap.ActiveFamily
import all PowerGap.AtWindow
import all PowerGap.LineCompare
import all PowerGap.LineFit
import all PowerGap.LineScalar
import all PowerGap.LineSlice
import all PowerGap.LongerAdaptiveWord
import all PowerGap.LongerArcStep
import all PowerGap.LongerArcWindow
import all PowerGap.LongerBalancedAdjoint
import all PowerGap.LongerBalancedPieces
import all PowerGap.LongerBiasedWord
import all PowerGap.LongerCheapScreen
import all PowerGap.LongerChoice
import all PowerGap.LongerCircleKernel
import all PowerGap.LongerCoreCluster
import all PowerGap.LongerDesignAscent
import all PowerGap.LongerDiagonalNorm
import all PowerGap.LongerDiscAdvance
import all PowerGap.LongerDiscOrders
import all PowerGap.LongerDiscParseval
import all PowerGap.LongerDiscReturnTail
import all PowerGap.LongerDiscSlopes
import all PowerGap.LongerDisjointProduct
import all PowerGap.LongerEnergySpread
import all PowerGap.LongerFieldLine
import all PowerGap.LongerFieldReflection
import all PowerGap.LongerFieldSquareRecord
import all PowerGap.LongerFifthRemainder
import all PowerGap.LongerFittedScale
import all PowerGap.LongerFlatPair
import all PowerGap.LongerGramDisplacement
import all PowerGap.LongerGramTail
import all PowerGap.LongerGramTarget
import all PowerGap.LongerGramWeight
import all PowerGap.LongerIncidentPurity
import all PowerGap.LongerJoinedWeight
import all PowerGap.LongerKernelBase
import all PowerGap.LongerKernelCost
import all PowerGap.LongerLocalRigidity
import all PowerGap.LongerMaxPower
import all PowerGap.LongerMeetingPairs
import all PowerGap.LongerMixedDiagonal
import all PowerGap.LongerMixedEntry
import all PowerGap.LongerOneRemoval
import all PowerGap.LongerOrbitExclusion
import all PowerGap.LongerOrderInterpolator
import all PowerGap.LongerPairBranch
import all PowerGap.LongerPairSmallCost
import all PowerGap.LongerPairedErrors
import all PowerGap.LongerPartOrbit
import all PowerGap.LongerPhaseCluster
import all PowerGap.LongerPowerFilter
import all PowerGap.LongerPrelude
import all PowerGap.LongerProjectionCapture
import all PowerGap.LongerRayScore
import all PowerGap.LongerRealPhase
import all PowerGap.LongerRecord
import all PowerGap.LongerRectangularFactors
import all PowerGap.LongerRegroupSlot
import all PowerGap.LongerResponse
import all PowerGap.LongerRootAverage
import all PowerGap.LongerRotationMean
import all PowerGap.LongerSampleSelection
import all PowerGap.LongerScaledOverlap
import all PowerGap.LongerScaledRoom
import all PowerGap.LongerScreenTerm
import all PowerGap.LongerSelect
import all PowerGap.LongerShellCost
import all PowerGap.LongerSkewExpect
import all PowerGap.LongerStableSum
import all PowerGap.LongerStop
import all PowerGap.LongerSymmetricDegree
import all PowerGap.LongerTierFit
import all PowerGap.LongerTierSchedule
import all PowerGap.LongerTraceCost
import all PowerGap.LongerTransposeBlocks
import all PowerGap.LongerTripleTerms
import all PowerGap.LongerTurnTolerance
import all PowerGap.LongerTwoAscents
import all PowerGap.LongerWeightedDerivative
import all PowerGap.LongerWidth
import all PowerGap.PowerClipped
import all PowerGap.PowerQuiet
import all PowerGap.SliceAdjoint
import all PowerGap.SliceAlign
import all PowerGap.SliceAverage
import all PowerGap.SliceBase
import all PowerGap.SliceBounds
import all PowerGap.SliceCap
import all PowerGap.SliceCommon
import all PowerGap.SliceComplex
import all PowerGap.SliceConflict
import all PowerGap.SliceConjugates
import all PowerGap.SliceControl
import all PowerGap.SliceDigits
import all PowerGap.SliceEntries
import all PowerGap.SliceExclusion
import all PowerGap.SliceFourth
import all PowerGap.SliceGram
import all PowerGap.SliceIteration
import all PowerGap.SliceJet
import all PowerGap.SliceLie
import all PowerGap.SliceLimit
import all PowerGap.SliceNormal
import all PowerGap.SliceOrbit
import all PowerGap.SlicePlane
import all PowerGap.SlicePlaneCut
import all PowerGap.SliceProjection
import all PowerGap.SlicePulse
import all PowerGap.SliceRigidity
import all PowerGap.SliceScale
import all PowerGap.SliceShift
import all PowerGap.SliceSlots
import all PowerGap.SliceSmoothCost
import all PowerGap.SliceSmoothing
import all PowerGap.SliceSupport
import all PowerGap.SliceTable
import all PowerGap.SliceTowers
import all PowerGap.SliceWindow
import all PowerGap.SliceWord
import all PowerGap.TermAdjust
import all PowerGap.TermAll
import all PowerGap.TermAllClose
import all PowerGap.TermAlphabet
import all PowerGap.TermBit
import all PowerGap.TermBoth
import all PowerGap.TermBundle
import all PowerGap.TermCentral
import all PowerGap.TermChain
import all PowerGap.TermChunks
import all PowerGap.TermClock
import all PowerGap.TermCorrect
import all PowerGap.TermCount
import all PowerGap.TermCross
import all PowerGap.TermEnd
import all PowerGap.TermFees
import all PowerGap.TermFill
import all PowerGap.TermFinish
import all PowerGap.TermFront
import all PowerGap.TermLabels
import all PowerGap.TermLift
import all PowerGap.TermLocal
import all PowerGap.TermLoop
import all PowerGap.TermMake
import all PowerGap.TermMass
import all PowerGap.TermMatch
import all PowerGap.TermOne
import all PowerGap.TermOrbit
import all PowerGap.TermOuter
import all PowerGap.TermPass
import all PowerGap.TermPay
import all PowerGap.TermPick
import all PowerGap.TermPlane
import all PowerGap.TermPrice
import all PowerGap.TermPriceAll
import all PowerGap.TermRadius
import all PowerGap.TermRange
import all PowerGap.TermReject
import all PowerGap.TermRelative
import all PowerGap.TermRest
import all PowerGap.TermRestricted
import all PowerGap.TermScalar
import all PowerGap.TermSeed
import all PowerGap.TermShift
import all PowerGap.TermShrink
import all PowerGap.TermSizes
import all PowerGap.TermTicks
import all PowerGap.TermTogether
import all PowerGap.TermTolls
import all PowerGap.TermTransfer
import all PowerGap.TermTurn
import all PowerGap.WindowCap
import all PowerGap.BridgeAdvance
import all PowerGap.BridgeCount
import all PowerGap.BridgeLength
import all PowerGap.BridgeMean
import all PowerGap.BridgeOrbit
import all PowerGap.BridgePair
import all PowerGap.BridgeRamsey
import all PowerGap.BridgeResonance
import all PowerGap.BridgeSecond
import all PowerGap.BridgeStart
import all PowerGap.BulkBudget
import all PowerGap.BulkCharge
import all PowerGap.BulkCompare
import all PowerGap.BulkCost
import all PowerGap.BulkCycle
import all PowerGap.BulkEnergy
import all PowerGap.BulkExcess
import all PowerGap.BulkGrid
import all PowerGap.BulkIndependent
import all PowerGap.BulkLens
import all PowerGap.BulkMass
import all PowerGap.BulkNear
import all PowerGap.BulkPieces
import all PowerGap.BulkPolar
import all PowerGap.BulkPositive
import all PowerGap.BulkScatter
import all PowerGap.BulkScattered
import all PowerGap.BulkSignal
import all PowerGap.BulkStrong
import all PowerGap.BulkUpper
import all PowerGap.ConvexAllowance
import all PowerGap.ConvexDescent
import all PowerGap.ConvexPacking
import all PowerGap.ConvexSelection
import all PowerGap.MeshMargin
import all PowerGap.MeshPacking
import all PowerGap.VariableRecords
import all PowerGap.ReserveExpansion
import all PowerGap.CapSpan
import all PowerGap.MidLongAdaptiveWord
import all PowerGap.MidLongArcStep
import all PowerGap.MidLongArcWindow
import all PowerGap.MidLongBalancedAdjoint
import all PowerGap.MidLongBalancedPieces
import all PowerGap.MidLongBiasedWord
import all PowerGap.MidLongCheapScreen
import all PowerGap.MidLongChoice
import all PowerGap.MidLongCircleKernel
import all PowerGap.MidLongCoreCluster
import all PowerGap.MidLongDesignAscent
import all PowerGap.MidLongDiagonalNorm
import all PowerGap.MidLongDiscAdvance
import all PowerGap.MidLongDiscOrders
import all PowerGap.MidLongDiscParseval
import all PowerGap.MidLongDiscReturnTail
import all PowerGap.MidLongDiscSlopes
import all PowerGap.MidLongDisjointProduct
import all PowerGap.MidLongEnergySpread
import all PowerGap.MidLongFieldLine
import all PowerGap.MidLongFieldReflection
import all PowerGap.MidLongFieldSquareRecord
import all PowerGap.MidLongFifthRemainder
import all PowerGap.MidLongFittedScale
import all PowerGap.MidLongFlatPair
import all PowerGap.MidLongGramDisplacement
import all PowerGap.MidLongGramTail
import all PowerGap.MidLongGramTarget
import all PowerGap.MidLongGramWeight
import all PowerGap.MidLongIncidentPurity
import all PowerGap.MidLongJoinedWeight
import all PowerGap.MidLongKernelBase
import all PowerGap.MidLongKernelCost
import all PowerGap.MidLongLocalRigidity
import all PowerGap.MidLongMaxPower
import all PowerGap.MidLongMeetingPairs
import all PowerGap.MidLongMixedDiagonal
import all PowerGap.MidLongMixedEntry
import all PowerGap.MidLongOneRemoval
import all PowerGap.MidLongOrbitExclusion
import all PowerGap.MidLongOrderInterpolator
import all PowerGap.MidLongPairBranch
import all PowerGap.MidLongPairSmallCost
import all PowerGap.MidLongPairedErrors
import all PowerGap.MidLongPartOrbit
import all PowerGap.MidLongPhaseCluster
import all PowerGap.MidLongPowerFilter
import all PowerGap.MidLongPrelude
import all PowerGap.MidLongProjectionCapture
import all PowerGap.MidLongRayScore
import all PowerGap.MidLongRealPhase
import all PowerGap.MidLongRecord
import all PowerGap.MidLongRectangularFactors
import all PowerGap.MidLongRegroupSlot
import all PowerGap.MidLongResponse
import all PowerGap.MidLongRootAverage
import all PowerGap.MidLongRotationMean
import all PowerGap.MidLongSampleSelection
import all PowerGap.MidLongScaledOverlap
import all PowerGap.MidLongScaledRoom
import all PowerGap.MidLongScreenTerm
import all PowerGap.MidLongSelect
import all PowerGap.MidLongShellCost
import all PowerGap.MidLongSkewExpect
import all PowerGap.MidLongStableSum
import all PowerGap.MidLongStop
import all PowerGap.MidLongSymmetricDegree
import all PowerGap.MidLongTierFit
import all PowerGap.MidLongTierSchedule
import all PowerGap.MidLongTraceCost
import all PowerGap.MidLongTransposeBlocks
import all PowerGap.MidLongTripleTerms
import all PowerGap.MidLongTurnTolerance
import all PowerGap.MidLongTwoAscents
import all PowerGap.MidLongWeightedDerivative
import all PowerGap.MidLongWidth
import all PowerGap.NestedDirect
import all PowerGap.NestedScale
import all PowerGap.ShorterAnchoredCover
import all PowerGap.ShorterArrayWords
import all PowerGap.ShorterConjugateMoments
import all PowerGap.ShorterDiagonalSum
import all PowerGap.ShorterDiscComplex
import all PowerGap.ShorterDiscRegular
import all PowerGap.ShorterDiscReturnStart
import all PowerGap.ShorterDiscShift
import all PowerGap.ShorterFibreScore
import all PowerGap.ShorterFieldColumn
import all PowerGap.ShorterFirstMoment
import all PowerGap.ShorterGaussianFour
import all PowerGap.ShorterGramBulk
import all PowerGap.ShorterGramCutoff
import all PowerGap.ShorterGramOptionTrace
import all PowerGap.ShorterGramTrace
import all PowerGap.ShorterGramVacant
import all PowerGap.ShorterJetRoom
import all PowerGap.ShorterJetSeparation
import all PowerGap.ShorterJoinedRule
import all PowerGap.ShorterJointCluster
import all PowerGap.ShorterKernelFlip
import all PowerGap.ShorterLocalLadder
import all PowerGap.ShorterNearScalar
import all PowerGap.ShorterOrbitExclusion
import all PowerGap.ShorterPairMass
import all PowerGap.ShorterPartialMotion
import all PowerGap.ShorterProjectedSkew
import all PowerGap.ShorterProjectionCapture
import all PowerGap.ShorterPulseCommutator
import all PowerGap.ShorterRadialField
import all PowerGap.ShorterRawFit
import all PowerGap.ShorterRayScore
import all PowerGap.ShorterRemovalBudget
import all PowerGap.ShorterScoreCost
import all PowerGap.ShorterScoreOdds
import all PowerGap.ShorterScoreRows
import all PowerGap.ShorterScreenRow
import all PowerGap.ShorterShieldedRule
import all PowerGap.ShorterSignedNoise
import all PowerGap.ShorterSlotTest
import all PowerGap.ShorterSpectralMinor
import all PowerGap.ShorterSphericalCode
import all PowerGap.ShorterSpreadRise
import all PowerGap.ShorterSteadyLedger
import all PowerGap.ShorterSymLaw
import all PowerGap.ShorterTierRemoval
import all PowerGap.ShorterTwiceInserts
import all PowerGap.ShorterTwoAscents
import all PowerGap.ShorterWalshFreeze
import all PowerGap.ShorterWalshTags
import all PowerGap.ShorterWordTest
import all PowerGap.DeepAdaptiveWord
import all PowerGap.DeepArcStep
import all PowerGap.DeepArcWindow
import all PowerGap.DeepBalancedAdjoint
import all PowerGap.DeepBalancedPieces
import all PowerGap.DeepBiasedWord
import all PowerGap.DeepCheapScreen
import all PowerGap.DeepCircleKernel
import all PowerGap.DeepCoreCluster
import all PowerGap.DeepDesignAscent
import all PowerGap.DeepDiagonalNorm
import all PowerGap.DeepDiscAdvance
import all PowerGap.DeepDiscOrders
import all PowerGap.DeepDiscParseval
import all PowerGap.DeepDiscReturnTail
import all PowerGap.DeepDiscSlopes
import all PowerGap.DeepDisjointProduct
import all PowerGap.DeepEnergySpread
import all PowerGap.DeepFieldLine
import all PowerGap.DeepFieldReflection
import all PowerGap.DeepFieldSquareRecord
import all PowerGap.DeepFifthRemainder
import all PowerGap.DeepFittedScale
import all PowerGap.DeepFlatPair
import all PowerGap.DeepGramDisplacement
import all PowerGap.DeepGramTail
import all PowerGap.DeepGramTarget
import all PowerGap.DeepGramWeight
import all PowerGap.DeepIncidentPurity
import all PowerGap.DeepJoinedWeight
import all PowerGap.DeepKernelBase
import all PowerGap.DeepKernelCost
import all PowerGap.DeepLocalRigidity
import all PowerGap.DeepMaxPower
import all PowerGap.DeepMeetingPairs
import all PowerGap.DeepMixedDiagonal
import all PowerGap.DeepMixedEntry
import all PowerGap.DeepOneRemoval
import all PowerGap.DeepOrbitExclusion
import all PowerGap.DeepOrderInterpolator
import all PowerGap.DeepPairBranch
import all PowerGap.DeepPairSmallCost
import all PowerGap.DeepPairedErrors
import all PowerGap.DeepPartOrbit
import all PowerGap.DeepPhaseCluster
import all PowerGap.DeepPowerFilter
import all PowerGap.DeepPrelude
import all PowerGap.DeepProjectionCapture
import all PowerGap.DeepRayScore
import all PowerGap.DeepRealPhase
import all PowerGap.DeepRecord
import all PowerGap.DeepRectangularFactors
import all PowerGap.DeepRegroupSlot
import all PowerGap.DeepResponse
import all PowerGap.DeepRootAverage
import all PowerGap.DeepRotationMean
import all PowerGap.DeepSampleSelection
import all PowerGap.DeepScaledOverlap
import all PowerGap.DeepScaledRoom
import all PowerGap.DeepScreenTerm
import all PowerGap.DeepSelect
import all PowerGap.DeepShellCost
import all PowerGap.DeepSkewExpect
import all PowerGap.DeepStableSum
import all PowerGap.DeepStop
import all PowerGap.DeepSymmetricDegree
import all PowerGap.DeepTierFit
import all PowerGap.DeepTierSchedule
import all PowerGap.DeepTraceCost
import all PowerGap.DeepTransposeBlocks
import all PowerGap.DeepTripleTerms
import all PowerGap.DeepTurnTolerance
import all PowerGap.DeepTwoAscents
import all PowerGap.DeepWeightedDerivative
import all PowerGap.FineShadow
import all PowerGap.ShorterAbelianScale
import all PowerGap.ShorterAngleSeparation
import all PowerGap.ShorterArcRep
import all PowerGap.ShorterBulkCycle
import all PowerGap.ShorterCappedLoss
import all PowerGap.ShorterCircleDeficit
import all PowerGap.ShorterCoreTrace
import all PowerGap.ShorterCountingBlock
import all PowerGap.ShorterCovariance
import all PowerGap.ShorterKernelUnion
import all PowerGap.ShorterLocalChunkCell
import all PowerGap.ShorterLocalFitCount
import all PowerGap.ShorterLocalProbes
import all PowerGap.ShorterLongerAdaptiveWord
import all PowerGap.ShorterLongerArcStep
import all PowerGap.ShorterLongerArcWindow
import all PowerGap.ShorterLongerBalancedAdjoint
import all PowerGap.ShorterLongerBalancedPieces
import all PowerGap.ShorterLongerBiasedWord
import all PowerGap.ShorterLongerCheapScreen
import all PowerGap.ShorterLongerCircleKernel
import all PowerGap.ShorterLongerCoreCluster
import all PowerGap.ShorterLongerDesignAscent
import all PowerGap.ShorterLongerDiagonalNorm
import all PowerGap.ShorterLongerDiscAdvance
import all PowerGap.ShorterLongerDiscOrders
import all PowerGap.ShorterLongerDiscParseval
import all PowerGap.ShorterLongerDiscReturnTail
import all PowerGap.ShorterLongerDiscSlopes
import all PowerGap.ShorterLongerDisjointProduct
import all PowerGap.ShorterLongerEnergySpread
import all PowerGap.ShorterLongerFieldLine
import all PowerGap.ShorterLongerFieldReflection
import all PowerGap.ShorterLongerFieldSquareRecord
import all PowerGap.ShorterLongerFifthRemainder
import all PowerGap.ShorterLongerFittedScale
import all PowerGap.ShorterLongerFlatPair
import all PowerGap.ShorterLongerGramDisplacement
import all PowerGap.ShorterLongerGramTail
import all PowerGap.ShorterLongerGramTarget
import all PowerGap.ShorterLongerGramWeight
import all PowerGap.ShorterLongerIncidentPurity
import all PowerGap.ShorterLongerJoinedWeight
import all PowerGap.ShorterLongerKernelBase
import all PowerGap.ShorterLongerKernelCost
import all PowerGap.ShorterLongerLocalRigidity
import all PowerGap.ShorterLongerMaxPower
import all PowerGap.ShorterLongerMeetingPairs
import all PowerGap.ShorterLongerMixedDiagonal
import all PowerGap.ShorterLongerMixedEntry
import all PowerGap.ShorterLongerOneRemoval
import all PowerGap.ShorterLongerOrderInterpolator
import all PowerGap.ShorterLongerPairBranch
import all PowerGap.ShorterLongerPairSmallCost
import all PowerGap.ShorterLongerPairedErrors
import all PowerGap.ShorterLongerPartOrbit
import all PowerGap.ShorterLongerPhaseCluster
import all PowerGap.ShorterLongerPowerFilter
import all PowerGap.ShorterLongerPrelude
import all PowerGap.ShorterLongerProjectionCapture
import all PowerGap.ShorterLongerRayScore
import all PowerGap.ShorterLongerRealPhase
import all PowerGap.ShorterLongerRecord
import all PowerGap.ShorterLongerRectangularFactors
import all PowerGap.ShorterLongerRegroupSlot
import all PowerGap.ShorterLongerResponse
import all PowerGap.ShorterLongerRootAverage
import all PowerGap.ShorterLongerRotationMean
import all PowerGap.ShorterLongerSampleSelection
import all PowerGap.ShorterLongerScaledOverlap
import all PowerGap.ShorterLongerScaledRoom
import all PowerGap.ShorterLongerScreenTerm
import all PowerGap.ShorterLongerSelect
import all PowerGap.ShorterLongerShellCost
import all PowerGap.ShorterLongerSkewExpect
import all PowerGap.ShorterLongerStableSum
import all PowerGap.ShorterLongerStop
import all PowerGap.ShorterLongerSymmetricDegree
import all PowerGap.ShorterLongerTierFit
import all PowerGap.ShorterLongerTierSchedule
import all PowerGap.ShorterLongerTraceCost
import all PowerGap.ShorterLongerTransposeBlocks
import all PowerGap.ShorterLongerTripleTerms
import all PowerGap.ShorterLongerTurnTolerance
import all PowerGap.ShorterLongerTwoAscents
import all PowerGap.ShorterLongerWeightedDerivative
import all PowerGap.ShorterLongerWidth
import all PowerGap.ShorterOrderInterpolator
import all PowerGap.ShorterOutputIntegral
import all PowerGap.ShorterPhaseAverage
import all PowerGap.ShorterPlaneCommon
import all PowerGap.ShorterPowerSieve
import all PowerGap.ShorterRankBlock
import all PowerGap.ShorterSmallInitial
import all PowerGap.ShorterSparseProjection
import all PowerGap.ShorterSummandActions
import all PowerGap.ShorterSymmetricDegree
import all PowerGap.ShorterTermPrice
import all PowerGap.ShorterWeakScale
import all PowerGap.MeshReopen
import all PowerGap.ShorterRankUpgrade
import all PowerGap.ShorterSquareCount
import all PowerGap.TraceBudget
import all PowerGap.FasterAbelianScale
import all PowerGap.FasterAnchoredCover
import all PowerGap.FasterAngleSeparation
import all PowerGap.FasterArcRep
import all PowerGap.FasterArrayWords
import all PowerGap.FasterBulkCycle
import all PowerGap.FasterCappedLoss
import all PowerGap.FasterCircleDeficit
import all PowerGap.FasterConjugateMoments
import all PowerGap.FasterCoreTrace
import all PowerGap.FasterCountingBlock
import all PowerGap.FasterCovariance
import all PowerGap.FasterDiagonalSum
import all PowerGap.FasterDiscComplex
import all PowerGap.FasterDiscRegular
import all PowerGap.FasterDiscReturnStart
import all PowerGap.FasterDiscShift
import all PowerGap.FasterFibreScore
import all PowerGap.FasterFieldColumn
import all PowerGap.FasterFirstMoment
import all PowerGap.FasterGaussianFour
import all PowerGap.FasterGramBulk
import all PowerGap.FasterGramCutoff
import all PowerGap.FasterGramOptionTrace
import all PowerGap.FasterGramTrace
import all PowerGap.FasterGramVacant
import all PowerGap.FasterJetRoom
import all PowerGap.FasterJetSeparation
import all PowerGap.FasterJoinedRule
import all PowerGap.FasterJointCluster
import all PowerGap.FasterKernelFlip
import all PowerGap.FasterKernelUnion
import all PowerGap.FasterLocalChunkCell
import all PowerGap.FasterLocalFitCount
import all PowerGap.FasterLocalLadder
import all PowerGap.FasterLocalProbes
import all PowerGap.FasterLongerAdaptiveWord
import all PowerGap.FasterLongerArcStep
import all PowerGap.FasterLongerArcWindow
import all PowerGap.FasterLongerBalancedAdjoint
import all PowerGap.FasterLongerBalancedPieces
import all PowerGap.FasterLongerBiasedWord
import all PowerGap.FasterLongerCheapScreen
import all PowerGap.FasterLongerCircleKernel
import all PowerGap.FasterLongerCoreCluster
import all PowerGap.FasterLongerDesignAscent
import all PowerGap.FasterLongerDiagonalNorm
import all PowerGap.FasterLongerDiscAdvance
import all PowerGap.FasterLongerDiscOrders
import all PowerGap.FasterLongerDiscParseval
import all PowerGap.FasterLongerDiscReturnTail
import all PowerGap.FasterLongerDiscSlopes
import all PowerGap.FasterLongerDisjointProduct
import all PowerGap.FasterLongerEnergySpread
import all PowerGap.FasterLongerFieldLine
import all PowerGap.FasterLongerFieldReflection
import all PowerGap.FasterLongerFieldSquareRecord
import all PowerGap.FasterLongerFifthRemainder
import all PowerGap.FasterLongerFittedScale
import all PowerGap.FasterLongerFlatPair
import all PowerGap.FasterLongerGramDisplacement
import all PowerGap.FasterLongerGramTail
import all PowerGap.FasterLongerGramTarget
import all PowerGap.FasterLongerGramWeight
import all PowerGap.FasterLongerIncidentPurity
import all PowerGap.FasterLongerJoinedWeight
import all PowerGap.FasterLongerKernelBase
import all PowerGap.FasterLongerKernelCost
import all PowerGap.FasterLongerLocalRigidity
import all PowerGap.FasterLongerMaxPower
import all PowerGap.FasterLongerMeetingPairs
import all PowerGap.FasterLongerMixedDiagonal
import all PowerGap.FasterLongerMixedEntry
import all PowerGap.FasterLongerOneRemoval
import all PowerGap.FasterLongerOrderInterpolator
import all PowerGap.FasterLongerPairBranch
import all PowerGap.FasterLongerPairSmallCost
import all PowerGap.FasterLongerPairedErrors
import all PowerGap.FasterLongerPartOrbit
import all PowerGap.FasterLongerPhaseCluster
import all PowerGap.FasterLongerPowerFilter
import all PowerGap.FasterLongerPrelude
import all PowerGap.FasterLongerProjectionCapture
import all PowerGap.FasterLongerRayScore
import all PowerGap.FasterLongerRealPhase
import all PowerGap.FasterLongerRecord
import all PowerGap.FasterLongerRectangularFactors
import all PowerGap.FasterLongerRegroupSlot
import all PowerGap.FasterLongerResponse
import all PowerGap.FasterLongerRootAverage
import all PowerGap.FasterLongerRotationMean
import all PowerGap.FasterLongerSampleSelection
import all PowerGap.FasterLongerScaledOverlap
import all PowerGap.FasterLongerScaledRoom
import all PowerGap.FasterLongerScreenTerm
import all PowerGap.FasterLongerSelect
import all PowerGap.FasterLongerShellCost
import all PowerGap.FasterLongerSkewExpect
import all PowerGap.FasterLongerStableSum
import all PowerGap.FasterLongerStop
import all PowerGap.FasterLongerSymmetricDegree
import all PowerGap.FasterLongerTierFit
import all PowerGap.FasterLongerTierSchedule
import all PowerGap.FasterLongerTraceCost
import all PowerGap.FasterLongerTransposeBlocks
import all PowerGap.FasterLongerTripleTerms
import all PowerGap.FasterLongerTurnTolerance
import all PowerGap.FasterLongerTwoAscents
import all PowerGap.FasterLongerWeightedDerivative
import all PowerGap.FasterLongerWidth
import all PowerGap.FasterNearScalar
import all PowerGap.FasterOrbitExclusion
import all PowerGap.FasterOrderInterpolator
import all PowerGap.FasterOutputIntegral
import all PowerGap.FasterPairMass
import all PowerGap.FasterPartialMotion
import all PowerGap.FasterPhaseAverage
import all PowerGap.FasterPlaneCommon
import all PowerGap.FasterPowerSieve
import all PowerGap.FasterProjectedSkew
import all PowerGap.FasterProjectionCapture
import all PowerGap.FasterPulseCommutator
import all PowerGap.FasterRadialField
import all PowerGap.FasterRankBlock
import all PowerGap.FasterRankUpgrade
import all PowerGap.FasterRawFit
import all PowerGap.FasterRayScore
import all PowerGap.FasterRemovalBudget
import all PowerGap.FasterScoreCost
import all PowerGap.FasterScoreOdds
import all PowerGap.FasterScoreRows
import all PowerGap.FasterScreenRow
import all PowerGap.FasterShieldedRule
import all PowerGap.FasterSignedNoise
import all PowerGap.FasterSlotTest
import all PowerGap.FasterSmallInitial
import all PowerGap.FasterSparseProjection
import all PowerGap.FasterSpectralMinor
import all PowerGap.FasterSphericalCode
import all PowerGap.FasterSpreadRise
import all PowerGap.FasterSquareCount
import all PowerGap.FasterSteadyLedger
import all PowerGap.FasterSummandActions
import all PowerGap.FasterSymLaw
import all PowerGap.FasterSymmetricDegree
import all PowerGap.FasterTermPrice
import all PowerGap.FasterTierRemoval
import all PowerGap.FasterTwiceInserts
import all PowerGap.FasterTwoAscents
import all PowerGap.FasterWalshFreeze
import all PowerGap.FasterWalshTags
import all PowerGap.FasterWeakScale
import all PowerGap.FasterWordTest
import all PowerGap.MidDeepAdaptiveWord
import all PowerGap.MidDeepArcStep
import all PowerGap.MidDeepArcWindow
import all PowerGap.MidDeepBalancedAdjoint
import all PowerGap.MidDeepBalancedPieces
import all PowerGap.MidDeepBiasedWord
import all PowerGap.MidDeepCheapScreen
import all PowerGap.MidDeepCircleKernel
import all PowerGap.MidDeepCoreCluster
import all PowerGap.MidDeepDesignAscent
import all PowerGap.MidDeepDiagonalNorm
import all PowerGap.MidDeepDiscAdvance
import all PowerGap.MidDeepDiscOrders
import all PowerGap.MidDeepDiscParseval
import all PowerGap.MidDeepDiscReturnTail
import all PowerGap.MidDeepDiscSlopes
import all PowerGap.MidDeepDisjointProduct
import all PowerGap.MidDeepEnergySpread
import all PowerGap.MidDeepFieldLine
import all PowerGap.MidDeepFieldReflection
import all PowerGap.MidDeepFieldSquareRecord
import all PowerGap.MidDeepFifthRemainder
import all PowerGap.MidDeepFittedScale
import all PowerGap.MidDeepFlatPair
import all PowerGap.MidDeepGramDisplacement
import all PowerGap.MidDeepGramTail
import all PowerGap.MidDeepGramTarget
import all PowerGap.MidDeepGramWeight
import all PowerGap.MidDeepIncidentPurity
import all PowerGap.MidDeepJoinedWeight
import all PowerGap.MidDeepKernelBase
import all PowerGap.MidDeepKernelCost
import all PowerGap.MidDeepLocalRigidity
import all PowerGap.MidDeepMaxPower
import all PowerGap.MidDeepMeetingPairs
import all PowerGap.MidDeepMixedDiagonal
import all PowerGap.MidDeepMixedEntry
import all PowerGap.MidDeepOneRemoval
import all PowerGap.MidDeepOrbitExclusion
import all PowerGap.MidDeepOrderInterpolator
import all PowerGap.MidDeepPairBranch
import all PowerGap.MidDeepPairSmallCost
import all PowerGap.MidDeepPairedErrors
import all PowerGap.MidDeepPartOrbit
import all PowerGap.MidDeepPhaseCluster
import all PowerGap.MidDeepPowerFilter
import all PowerGap.MidDeepPrelude
import all PowerGap.MidDeepProjectionCapture
import all PowerGap.MidDeepRayScore
import all PowerGap.MidDeepRealPhase
import all PowerGap.MidDeepRecord
import all PowerGap.MidDeepRectangularFactors
import all PowerGap.MidDeepRegroupSlot
import all PowerGap.MidDeepResponse
import all PowerGap.MidDeepRootAverage
import all PowerGap.MidDeepRotationMean
import all PowerGap.MidDeepSampleSelection
import all PowerGap.MidDeepScaledOverlap
import all PowerGap.MidDeepScaledRoom
import all PowerGap.MidDeepScreenTerm
import all PowerGap.MidDeepSelect
import all PowerGap.MidDeepShellCost
import all PowerGap.MidDeepSkewExpect
import all PowerGap.MidDeepStableSum
import all PowerGap.MidDeepStop
import all PowerGap.MidDeepSymmetricDegree
import all PowerGap.MidDeepTierFit
import all PowerGap.MidDeepTierSchedule
import all PowerGap.MidDeepTraceCost
import all PowerGap.MidDeepTransposeBlocks
import all PowerGap.MidDeepTripleTerms
import all PowerGap.MidDeepTurnTolerance
import all PowerGap.MidDeepTwoAscents
import all PowerGap.MidDeepWeightedDerivative
import all PowerGap.SwiftScale
import all PowerGap.ClosingAbelianScale
import all PowerGap.ClosingAnchoredCover
import all PowerGap.ClosingAngleSeparation
import all PowerGap.ClosingArcRep
import all PowerGap.ClosingArrayWords
import all PowerGap.ClosingBulkCycle
import all PowerGap.ClosingCappedLoss
import all PowerGap.ClosingCircleDeficit
import all PowerGap.ClosingConjugateMoments
import all PowerGap.ClosingCoreTrace
import all PowerGap.ClosingCountingBlock
import all PowerGap.ClosingCovariance
import all PowerGap.ClosingDiagonalSum
import all PowerGap.ClosingDiscComplex
import all PowerGap.ClosingDiscRegular
import all PowerGap.ClosingDiscReturnStart
import all PowerGap.ClosingDiscShift
import all PowerGap.ClosingFibreScore
import all PowerGap.ClosingFieldColumn
import all PowerGap.ClosingFirstMoment
import all PowerGap.ClosingGaussianFour
import all PowerGap.ClosingGramBulk
import all PowerGap.ClosingGramCutoff
import all PowerGap.ClosingGramOptionTrace
import all PowerGap.ClosingGramTrace
import all PowerGap.ClosingGramVacant
import all PowerGap.ClosingJetRoom
import all PowerGap.ClosingJetSeparation
import all PowerGap.ClosingJoinedRule
import all PowerGap.ClosingJointCluster
import all PowerGap.ClosingKernelFlip
import all PowerGap.ClosingKernelUnion
import all PowerGap.ClosingLocalChunkCell
import all PowerGap.ClosingLocalFitCount
import all PowerGap.ClosingLocalLadder
import all PowerGap.ClosingLocalProbes
import all PowerGap.ClosingLongerAdaptiveWord
import all PowerGap.ClosingLongerArcStep
import all PowerGap.ClosingLongerArcWindow
import all PowerGap.ClosingLongerBalancedAdjoint
import all PowerGap.ClosingLongerBalancedPieces
import all PowerGap.ClosingLongerBiasedWord
import all PowerGap.ClosingLongerCheapScreen
import all PowerGap.ClosingLongerCircleKernel
import all PowerGap.ClosingLongerCoreCluster
import all PowerGap.ClosingLongerDesignAscent
import all PowerGap.ClosingLongerDiagonalNorm
import all PowerGap.ClosingLongerDiscAdvance
import all PowerGap.ClosingLongerDiscOrders
import all PowerGap.ClosingLongerDiscParseval
import all PowerGap.ClosingLongerDiscReturnTail
import all PowerGap.ClosingLongerDiscSlopes
import all PowerGap.ClosingLongerDisjointProduct
import all PowerGap.ClosingLongerEnergySpread
import all PowerGap.ClosingLongerFieldLine
import all PowerGap.ClosingLongerFieldReflection
import all PowerGap.ClosingLongerFieldSquareRecord
import all PowerGap.ClosingLongerFifthRemainder
import all PowerGap.ClosingLongerFittedScale
import all PowerGap.ClosingLongerFlatPair
import all PowerGap.ClosingLongerGramDisplacement
import all PowerGap.ClosingLongerGramTail
import all PowerGap.ClosingLongerGramTarget
import all PowerGap.ClosingLongerGramWeight
import all PowerGap.ClosingLongerIncidentPurity
import all PowerGap.ClosingLongerJoinedWeight
import all PowerGap.ClosingLongerKernelBase
import all PowerGap.ClosingLongerKernelCost
import all PowerGap.ClosingLongerLocalRigidity
import all PowerGap.ClosingLongerMaxPower
import all PowerGap.ClosingLongerMeetingPairs
import all PowerGap.ClosingLongerMixedDiagonal
import all PowerGap.ClosingLongerMixedEntry
import all PowerGap.ClosingLongerOneRemoval
import all PowerGap.ClosingLongerOrderInterpolator
import all PowerGap.ClosingLongerPairBranch
import all PowerGap.ClosingLongerPairSmallCost
import all PowerGap.ClosingLongerPairedErrors
import all PowerGap.ClosingLongerPartOrbit
import all PowerGap.ClosingLongerPhaseCluster
import all PowerGap.ClosingLongerPowerFilter
import all PowerGap.ClosingLongerPrelude
import all PowerGap.ClosingLongerProjectionCapture
import all PowerGap.ClosingLongerRayScore
import all PowerGap.ClosingLongerRealPhase
import all PowerGap.ClosingLongerRecord
import all PowerGap.ClosingLongerRectangularFactors
import all PowerGap.ClosingLongerRegroupSlot
import all PowerGap.ClosingLongerResponse
import all PowerGap.ClosingLongerRootAverage
import all PowerGap.ClosingLongerRotationMean
import all PowerGap.ClosingLongerSampleSelection
import all PowerGap.ClosingLongerScaledOverlap
import all PowerGap.ClosingLongerScaledRoom
import all PowerGap.ClosingLongerScreenTerm
import all PowerGap.ClosingLongerSelect
import all PowerGap.ClosingLongerShellCost
import all PowerGap.ClosingLongerSkewExpect
import all PowerGap.ClosingLongerStableSum
import all PowerGap.ClosingLongerStop
import all PowerGap.ClosingLongerSymmetricDegree
import all PowerGap.ClosingLongerTierFit
import all PowerGap.ClosingLongerTierSchedule
import all PowerGap.ClosingLongerTraceCost
import all PowerGap.ClosingLongerTransposeBlocks
import all PowerGap.ClosingLongerTripleTerms
import all PowerGap.ClosingLongerTurnTolerance
import all PowerGap.ClosingLongerTwoAscents
import all PowerGap.ClosingLongerWeightedDerivative
import all PowerGap.ClosingLongerWidth
import all PowerGap.ClosingNearScalar
import all PowerGap.ClosingOrbitExclusion
import all PowerGap.ClosingOrderInterpolator
import all PowerGap.ClosingOutputIntegral
import all PowerGap.ClosingPairMass
import all PowerGap.ClosingPartialMotion
import all PowerGap.ClosingPhaseAverage
import all PowerGap.ClosingPlaneCommon
import all PowerGap.ClosingPowerSieve
import all PowerGap.ClosingProjectedSkew
import all PowerGap.ClosingProjectionCapture
import all PowerGap.ClosingPulseCommutator
import all PowerGap.ClosingRadialField
import all PowerGap.ClosingRankBlock
import all PowerGap.ClosingRankUpgrade
import all PowerGap.ClosingRawFit
import all PowerGap.ClosingRayScore
import all PowerGap.ClosingRemovalBudget
import all PowerGap.ClosingScoreCost
import all PowerGap.ClosingScoreOdds
import all PowerGap.ClosingScoreRows
import all PowerGap.ClosingScreenRow
import all PowerGap.ClosingShieldedRule
import all PowerGap.ClosingSignedNoise
import all PowerGap.ClosingSlotTest
import all PowerGap.ClosingSmallInitial
import all PowerGap.ClosingSparseProjection
import all PowerGap.ClosingSpectralMinor
import all PowerGap.ClosingSphericalCode
import all PowerGap.ClosingSpreadRise
import all PowerGap.ClosingSquareCount
import all PowerGap.ClosingSteadyLedger
import all PowerGap.ClosingSummandActions
import all PowerGap.ClosingSymLaw
import all PowerGap.ClosingSymmetricDegree
import all PowerGap.ClosingTermPrice
import all PowerGap.ClosingTierRemoval
import all PowerGap.ClosingTwiceInserts
import all PowerGap.ClosingTwoAscents
import all PowerGap.ClosingWalshFreeze
import all PowerGap.ClosingWalshTags
import all PowerGap.ClosingWeakScale
import all PowerGap.ClosingWordTest
import all PowerGap.LowDeepAdaptiveWord
import all PowerGap.LowDeepArcStep
import all PowerGap.LowDeepArcWindow
import all PowerGap.LowDeepBalancedAdjoint
import all PowerGap.LowDeepBalancedPieces
import all PowerGap.LowDeepBiasedWord
import all PowerGap.LowDeepCheapScreen
import all PowerGap.LowDeepCircleKernel
import all PowerGap.LowDeepCoreCluster
import all PowerGap.LowDeepDesignAscent
import all PowerGap.LowDeepDiagonalNorm
import all PowerGap.LowDeepDiscAdvance
import all PowerGap.LowDeepDiscOrders
import all PowerGap.LowDeepDiscParseval
import all PowerGap.LowDeepDiscReturnTail
import all PowerGap.LowDeepDiscSlopes
import all PowerGap.LowDeepDisjointProduct
import all PowerGap.LowDeepEnergySpread
import all PowerGap.LowDeepFieldLine
import all PowerGap.LowDeepFieldReflection
import all PowerGap.LowDeepFieldSquareRecord
import all PowerGap.LowDeepFifthRemainder
import all PowerGap.LowDeepFittedScale
import all PowerGap.LowDeepFlatPair
import all PowerGap.LowDeepGramDisplacement
import all PowerGap.LowDeepGramTail
import all PowerGap.LowDeepGramTarget
import all PowerGap.LowDeepGramWeight
import all PowerGap.LowDeepIncidentPurity
import all PowerGap.LowDeepJoinedWeight
import all PowerGap.LowDeepKernelBase
import all PowerGap.LowDeepKernelCost
import all PowerGap.LowDeepLocalRigidity
import all PowerGap.LowDeepMaxPower
import all PowerGap.LowDeepMeetingPairs
import all PowerGap.LowDeepMixedDiagonal
import all PowerGap.LowDeepMixedEntry
import all PowerGap.LowDeepOneRemoval
import all PowerGap.LowDeepOrbitExclusion
import all PowerGap.LowDeepOrderInterpolator
import all PowerGap.LowDeepPairBranch
import all PowerGap.LowDeepPairSmallCost
import all PowerGap.LowDeepPairedErrors
import all PowerGap.LowDeepPartOrbit
import all PowerGap.LowDeepPhaseCluster
import all PowerGap.LowDeepPowerFilter
import all PowerGap.LowDeepPrelude
import all PowerGap.LowDeepProjectionCapture
import all PowerGap.LowDeepRayScore
import all PowerGap.LowDeepRealPhase
import all PowerGap.LowDeepRecord
import all PowerGap.LowDeepRectangularFactors
import all PowerGap.LowDeepRegroupSlot
import all PowerGap.LowDeepResponse
import all PowerGap.LowDeepRootAverage
import all PowerGap.LowDeepRotationMean
import all PowerGap.LowDeepSampleSelection
import all PowerGap.LowDeepScaledOverlap
import all PowerGap.LowDeepScaledRoom
import all PowerGap.LowDeepScreenTerm
import all PowerGap.LowDeepSelect
import all PowerGap.LowDeepShellCost
import all PowerGap.LowDeepSkewExpect
import all PowerGap.LowDeepStableSum
import all PowerGap.LowDeepStop
import all PowerGap.LowDeepSymmetricDegree
import all PowerGap.LowDeepTierFit
import all PowerGap.LowDeepTierSchedule
import all PowerGap.LowDeepTraceCost
import all PowerGap.LowDeepTransposeBlocks
import all PowerGap.LowDeepTripleTerms
import all PowerGap.LowDeepTurnTolerance
import all PowerGap.LowDeepTwoAscents
import all PowerGap.LowDeepWeightedDerivative
import all PowerGap.LowLongAdaptiveWord
import all PowerGap.LowLongArcStep
import all PowerGap.LowLongArcWindow
import all PowerGap.LowLongBalancedAdjoint
import all PowerGap.LowLongBalancedPieces
import all PowerGap.LowLongBiasedWord
import all PowerGap.LowLongCheapScreen
import all PowerGap.LowLongChoice
import all PowerGap.LowLongCircleKernel
import all PowerGap.LowLongCoreCluster
import all PowerGap.LowLongDesignAscent
import all PowerGap.LowLongDiagonalNorm
import all PowerGap.LowLongDiscAdvance
import all PowerGap.LowLongDiscOrders
import all PowerGap.LowLongDiscParseval
import all PowerGap.LowLongDiscReturnTail
import all PowerGap.LowLongDiscSlopes
import all PowerGap.LowLongDisjointProduct
import all PowerGap.LowLongEnergySpread
import all PowerGap.LowLongFieldLine
import all PowerGap.LowLongFieldReflection
import all PowerGap.LowLongFieldSquareRecord
import all PowerGap.LowLongFifthRemainder
import all PowerGap.LowLongFittedScale
import all PowerGap.LowLongFlatPair
import all PowerGap.LowLongGramDisplacement
import all PowerGap.LowLongGramTail
import all PowerGap.LowLongGramTarget
import all PowerGap.LowLongGramWeight
import all PowerGap.LowLongIncidentPurity
import all PowerGap.LowLongJoinedWeight
import all PowerGap.LowLongKernelBase
import all PowerGap.LowLongKernelCost
import all PowerGap.LowLongLocalRigidity
import all PowerGap.LowLongMaxPower
import all PowerGap.LowLongMeetingPairs
import all PowerGap.LowLongMixedDiagonal
import all PowerGap.LowLongMixedEntry
import all PowerGap.LowLongOneRemoval
import all PowerGap.LowLongOrbitExclusion
import all PowerGap.LowLongOrderInterpolator
import all PowerGap.LowLongPairBranch
import all PowerGap.LowLongPairSmallCost
import all PowerGap.LowLongPairedErrors
import all PowerGap.LowLongPartOrbit
import all PowerGap.LowLongPhaseCluster
import all PowerGap.LowLongPowerFilter
import all PowerGap.LowLongPrelude
import all PowerGap.LowLongProjectionCapture
import all PowerGap.LowLongRayScore
import all PowerGap.LowLongRealPhase
import all PowerGap.LowLongRecord
import all PowerGap.LowLongRectangularFactors
import all PowerGap.LowLongRegroupSlot
import all PowerGap.LowLongResponse
import all PowerGap.LowLongRootAverage
import all PowerGap.LowLongRotationMean
import all PowerGap.LowLongSampleSelection
import all PowerGap.LowLongScaledOverlap
import all PowerGap.LowLongScaledRoom
import all PowerGap.LowLongScreenTerm
import all PowerGap.LowLongSelect
import all PowerGap.LowLongShellCost
import all PowerGap.LowLongSkewExpect
import all PowerGap.LowLongStableSum
import all PowerGap.LowLongStop
import all PowerGap.LowLongSymmetricDegree
import all PowerGap.LowLongTierFit
import all PowerGap.LowLongTierSchedule
import all PowerGap.LowLongTraceCost
import all PowerGap.LowLongTransposeBlocks
import all PowerGap.LowLongTripleTerms
import all PowerGap.LowLongTurnTolerance
import all PowerGap.LowLongTwoAscents
import all PowerGap.LowLongWeightedDerivative
import all PowerGap.LowLongWidth
import all PowerGap.PaceAbelianScale
import all PowerGap.PaceAnchoredCover
import all PowerGap.PaceAngleSeparation
import all PowerGap.PaceArcRep
import all PowerGap.PaceArrayWords
import all PowerGap.PaceBulkCycle
import all PowerGap.PaceCappedLoss
import all PowerGap.PaceCircleDeficit
import all PowerGap.PaceConjugateMoments
import all PowerGap.PaceCoreTrace
import all PowerGap.PaceCountingBlock
import all PowerGap.PaceCovariance
import all PowerGap.PaceDiagonalSum
import all PowerGap.PaceDiscComplex
import all PowerGap.PaceDiscRegular
import all PowerGap.PaceDiscReturnStart
import all PowerGap.PaceDiscShift
import all PowerGap.PaceFibreScore
import all PowerGap.PaceFieldColumn
import all PowerGap.PaceFirstMoment
import all PowerGap.PaceGaussianFour
import all PowerGap.PaceGramBulk
import all PowerGap.PaceGramCutoff
import all PowerGap.PaceGramOptionTrace
import all PowerGap.PaceGramTrace
import all PowerGap.PaceGramVacant
import all PowerGap.PaceJetRoom
import all PowerGap.PaceJetSeparation
import all PowerGap.PaceJoinedRule
import all PowerGap.PaceJointCluster
import all PowerGap.PaceKernelFlip
import all PowerGap.PaceKernelUnion
import all PowerGap.PaceLocalChunkCell
import all PowerGap.PaceLocalFitCount
import all PowerGap.PaceLocalLadder
import all PowerGap.PaceLocalProbes
import all PowerGap.PaceLongerAdaptiveWord
import all PowerGap.PaceLongerArcStep
import all PowerGap.PaceLongerArcWindow
import all PowerGap.PaceLongerBalancedAdjoint
import all PowerGap.PaceLongerBalancedPieces
import all PowerGap.PaceLongerBiasedWord
import all PowerGap.PaceLongerCheapScreen
import all PowerGap.PaceLongerCircleKernel
import all PowerGap.PaceLongerCoreCluster
import all PowerGap.PaceLongerDesignAscent
import all PowerGap.PaceLongerDiagonalNorm
import all PowerGap.PaceLongerDiscAdvance
import all PowerGap.PaceLongerDiscOrders
import all PowerGap.PaceLongerDiscParseval
import all PowerGap.PaceLongerDiscReturnTail
import all PowerGap.PaceLongerDiscSlopes
import all PowerGap.PaceLongerDisjointProduct
import all PowerGap.PaceLongerEnergySpread
import all PowerGap.PaceLongerFieldLine
import all PowerGap.PaceLongerFieldReflection
import all PowerGap.PaceLongerFieldSquareRecord
import all PowerGap.PaceLongerFifthRemainder
import all PowerGap.PaceLongerFittedScale
import all PowerGap.PaceLongerFlatPair
import all PowerGap.PaceLongerGramDisplacement
import all PowerGap.PaceLongerGramTail
import all PowerGap.PaceLongerGramTarget
import all PowerGap.PaceLongerGramWeight
import all PowerGap.PaceLongerIncidentPurity
import all PowerGap.PaceLongerJoinedWeight
import all PowerGap.PaceLongerKernelBase
import all PowerGap.PaceLongerKernelCost
import all PowerGap.PaceLongerLocalRigidity
import all PowerGap.PaceLongerMaxPower
import all PowerGap.PaceLongerMeetingPairs
import all PowerGap.PaceLongerMixedDiagonal
import all PowerGap.PaceLongerMixedEntry
import all PowerGap.PaceLongerOneRemoval
import all PowerGap.PaceLongerOrderInterpolator
import all PowerGap.PaceLongerPairBranch
import all PowerGap.PaceLongerPairSmallCost
import all PowerGap.PaceLongerPairedErrors
import all PowerGap.PaceLongerPartOrbit
import all PowerGap.PaceLongerPhaseCluster
import all PowerGap.PaceLongerPowerFilter
import all PowerGap.PaceLongerPrelude
import all PowerGap.PaceLongerProjectionCapture
import all PowerGap.PaceLongerRayScore
import all PowerGap.PaceLongerRealPhase
import all PowerGap.PaceLongerRecord
import all PowerGap.PaceLongerRectangularFactors
import all PowerGap.PaceLongerRegroupSlot
import all PowerGap.PaceLongerResponse
import all PowerGap.PaceLongerRootAverage
import all PowerGap.PaceLongerRotationMean
import all PowerGap.PaceLongerSampleSelection
import all PowerGap.PaceLongerScaledOverlap
import all PowerGap.PaceLongerScaledRoom
import all PowerGap.PaceLongerScreenTerm
import all PowerGap.PaceLongerSelect
import all PowerGap.PaceLongerShellCost
import all PowerGap.PaceLongerSkewExpect
import all PowerGap.PaceLongerStableSum
import all PowerGap.PaceLongerStop
import all PowerGap.PaceLongerSymmetricDegree
import all PowerGap.PaceLongerTierFit
import all PowerGap.PaceLongerTierSchedule
import all PowerGap.PaceLongerTraceCost
import all PowerGap.PaceLongerTransposeBlocks
import all PowerGap.PaceLongerTripleTerms
import all PowerGap.PaceLongerTurnTolerance
import all PowerGap.PaceLongerTwoAscents
import all PowerGap.PaceLongerWeightedDerivative
import all PowerGap.PaceLongerWidth
import all PowerGap.PaceNearScalar
import all PowerGap.PaceOrbitExclusion
import all PowerGap.PaceOrderInterpolator
import all PowerGap.PaceOutputIntegral
import all PowerGap.PacePairMass
import all PowerGap.PacePartialMotion
import all PowerGap.PacePhaseAverage
import all PowerGap.PacePlaneCommon
import all PowerGap.PacePowerSieve
import all PowerGap.PaceProjectedSkew
import all PowerGap.PaceProjectionCapture
import all PowerGap.PacePulseCommutator
import all PowerGap.PaceRadialField
import all PowerGap.PaceRankBlock
import all PowerGap.PaceRankUpgrade
import all PowerGap.PaceRawFit
import all PowerGap.PaceRayScore
import all PowerGap.PaceRemovalBudget
import all PowerGap.PaceScoreCost
import all PowerGap.PaceScoreOdds
import all PowerGap.PaceScoreRows
import all PowerGap.PaceScreenRow
import all PowerGap.PaceShieldedRule
import all PowerGap.PaceSignedNoise
import all PowerGap.PaceSlotTest
import all PowerGap.PaceSmallInitial
import all PowerGap.PaceSparseProjection
import all PowerGap.PaceSpectralMinor
import all PowerGap.PaceSphericalCode
import all PowerGap.PaceSpreadRise
import all PowerGap.PaceSquareCount
import all PowerGap.PaceSteadyLedger
import all PowerGap.PaceSummandActions
import all PowerGap.PaceSymLaw
import all PowerGap.PaceSymmetricDegree
import all PowerGap.PaceTermPrice
import all PowerGap.PaceTierRemoval
import all PowerGap.PaceTwiceInserts
import all PowerGap.PaceTwoAscents
import all PowerGap.PaceWalshFreeze
import all PowerGap.PaceWalshTags
import all PowerGap.PaceWeakScale
import all PowerGap.PaceWordTest
import all PowerGap.RangeThreeScale
import all PowerGap.RangeTwoScale
import all PowerGap.BriefAbelianScale
import all PowerGap.BriefAdaptiveStop
import all PowerGap.BriefAnchoredCover
import all PowerGap.BriefAngleSeparation
import all PowerGap.BriefArcNet
import all PowerGap.BriefArcPath
import all PowerGap.BriefArcRep
import all PowerGap.BriefArrayWords
import all PowerGap.BriefBridgeOrbit
import all PowerGap.BriefBulkCycle
import all PowerGap.BriefCappedLoss
import all PowerGap.BriefCircleDeficit
import all PowerGap.BriefConjugateMoments
import all PowerGap.BriefCoreTrace
import all PowerGap.BriefCountingBlock
import all PowerGap.BriefCovariance
import all PowerGap.BriefDeepAdaptiveWord
import all PowerGap.BriefDeepArcStep
import all PowerGap.BriefDeepArcWindow
import all PowerGap.BriefDeepBalancedAdjoint
import all PowerGap.BriefDeepBalancedPieces
import all PowerGap.BriefDeepBiasedWord
import all PowerGap.BriefDeepCheapScreen
import all PowerGap.BriefDeepCircleKernel
import all PowerGap.BriefDeepCoreCluster
import all PowerGap.BriefDeepDesignAscent
import all PowerGap.BriefDeepDiagonalNorm
import all PowerGap.BriefDeepDiscAdvance
import all PowerGap.BriefDeepDiscOrders
import all PowerGap.BriefDeepDiscParseval
import all PowerGap.BriefDeepDiscReturnTail
import all PowerGap.BriefDeepDiscSlopes
import all PowerGap.BriefDeepDisjointProduct
import all PowerGap.BriefDeepEnergySpread
import all PowerGap.BriefDeepFieldLine
import all PowerGap.BriefDeepFieldReflection
import all PowerGap.BriefDeepFieldSquareRecord
import all PowerGap.BriefDeepFifthRemainder
import all PowerGap.BriefDeepFittedScale
import all PowerGap.BriefDeepFlatPair
import all PowerGap.BriefDeepGramDisplacement
import all PowerGap.BriefDeepGramTail
import all PowerGap.BriefDeepGramTarget
import all PowerGap.BriefDeepGramWeight
import all PowerGap.BriefDeepIncidentPurity
import all PowerGap.BriefDeepJoinedWeight
import all PowerGap.BriefDeepKernelBase
import all PowerGap.BriefDeepKernelCost
import all PowerGap.BriefDeepLocalRigidity
import all PowerGap.BriefDeepMaxPower
import all PowerGap.BriefDeepMeetingPairs
import all PowerGap.BriefDeepMixedDiagonal
import all PowerGap.BriefDeepMixedEntry
import all PowerGap.BriefDeepOneRemoval
import all PowerGap.BriefDeepOrbitExclusion
import all PowerGap.BriefDeepOrderInterpolator
import all PowerGap.BriefDeepPairBranch
import all PowerGap.BriefDeepPairSmallCost
import all PowerGap.BriefDeepPairedErrors
import all PowerGap.BriefDeepPartOrbit
import all PowerGap.BriefDeepPhaseCluster
import all PowerGap.BriefDeepPowerFilter
import all PowerGap.BriefDeepPrelude
import all PowerGap.BriefDeepProjectionCapture
import all PowerGap.BriefDeepRayScore
import all PowerGap.BriefDeepRealPhase
import all PowerGap.BriefDeepRecord
import all PowerGap.BriefDeepRectangularFactors
import all PowerGap.BriefDeepRegroupSlot
import all PowerGap.BriefDeepResponse
import all PowerGap.BriefDeepRootAverage
import all PowerGap.BriefDeepRotationMean
import all PowerGap.BriefDeepSampleSelection
import all PowerGap.BriefDeepScaledOverlap
import all PowerGap.BriefDeepScaledRoom
import all PowerGap.BriefDeepScreenTerm
import all PowerGap.BriefDeepSelect
import all PowerGap.BriefDeepShellCost
import all PowerGap.BriefDeepSkewExpect
import all PowerGap.BriefDeepStableSum
import all PowerGap.BriefDeepStop
import all PowerGap.BriefDeepSymmetricDegree
import all PowerGap.BriefDeepTierFit
import all PowerGap.BriefDeepTierSchedule
import all PowerGap.BriefDeepTraceCost
import all PowerGap.BriefDeepTransposeBlocks
import all PowerGap.BriefDeepTripleTerms
import all PowerGap.BriefDeepTurnTolerance
import all PowerGap.BriefDeepTwoAscents
import all PowerGap.BriefDeepWeightedDerivative
import all PowerGap.BriefDiagonalSum
import all PowerGap.BriefDiscComplex
import all PowerGap.BriefDiscRegular
import all PowerGap.BriefDiscReturnStart
import all PowerGap.BriefDiscShift
import all PowerGap.BriefFibreScore
import all PowerGap.BriefFieldColumn
import all PowerGap.BriefFifthVariance
import all PowerGap.BriefFirstMoment
import all PowerGap.BriefGaussianFour
import all PowerGap.BriefGramBulk
import all PowerGap.BriefGramCutoff
import all PowerGap.BriefGramMean
import all PowerGap.BriefGramOptionTrace
import all PowerGap.BriefGramTrace
import all PowerGap.BriefGramVacant
import all PowerGap.BriefJetRoom
import all PowerGap.BriefJetSeparation
import all PowerGap.BriefJoinedRule
import all PowerGap.BriefJointCluster
import all PowerGap.BriefKernelFlip
import all PowerGap.BriefKernelUnion
import all PowerGap.BriefLocalChunkCell
import all PowerGap.BriefLocalFitCount
import all PowerGap.BriefLocalLadder
import all PowerGap.BriefLocalProbes
import all PowerGap.BriefLongerAdaptiveWord
import all PowerGap.BriefLongerArcStep
import all PowerGap.BriefLongerArcWindow
import all PowerGap.BriefLongerBalancedAdjoint
import all PowerGap.BriefLongerBalancedPieces
import all PowerGap.BriefLongerBiasedWord
import all PowerGap.BriefLongerCheapScreen
import all PowerGap.BriefLongerCircleKernel
import all PowerGap.BriefLongerCoreCluster
import all PowerGap.BriefLongerDesignAscent
import all PowerGap.BriefLongerDiagonalNorm
import all PowerGap.BriefLongerDiscAdvance
import all PowerGap.BriefLongerDiscOrders
import all PowerGap.BriefLongerDiscParseval
import all PowerGap.BriefLongerDiscReturnTail
import all PowerGap.BriefLongerDiscSlopes
import all PowerGap.BriefLongerDisjointProduct
import all PowerGap.BriefLongerEnergySpread
import all PowerGap.BriefLongerFieldLine
import all PowerGap.BriefLongerFieldReflection
import all PowerGap.BriefLongerFieldSquareRecord
import all PowerGap.BriefLongerFifthRemainder
import all PowerGap.BriefLongerFittedScale
import all PowerGap.BriefLongerFlatPair
import all PowerGap.BriefLongerGramDisplacement
import all PowerGap.BriefLongerGramTail
import all PowerGap.BriefLongerGramTarget
import all PowerGap.BriefLongerGramWeight
import all PowerGap.BriefLongerIncidentPurity
import all PowerGap.BriefLongerJoinedWeight
import all PowerGap.BriefLongerKernelBase
import all PowerGap.BriefLongerKernelCost
import all PowerGap.BriefLongerLocalRigidity
import all PowerGap.BriefLongerMaxPower
import all PowerGap.BriefLongerMeetingPairs
import all PowerGap.BriefLongerMixedDiagonal
import all PowerGap.BriefLongerMixedEntry
import all PowerGap.BriefLongerOneRemoval
import all PowerGap.BriefLongerOrderInterpolator
import all PowerGap.BriefLongerPairBranch
import all PowerGap.BriefLongerPairSmallCost
import all PowerGap.BriefLongerPairedErrors
import all PowerGap.BriefLongerPartOrbit
import all PowerGap.BriefLongerPhaseCluster
import all PowerGap.BriefLongerPowerFilter
import all PowerGap.BriefLongerPrelude
import all PowerGap.BriefLongerProjectionCapture
import all PowerGap.BriefLongerRayScore
import all PowerGap.BriefLongerRealPhase
import all PowerGap.BriefLongerRecord
import all PowerGap.BriefLongerRectangularFactors
import all PowerGap.BriefLongerRegroupSlot
import all PowerGap.BriefLongerResponse
import all PowerGap.BriefLongerRootAverage
import all PowerGap.BriefLongerRotationMean
import all PowerGap.BriefLongerSampleSelection
import all PowerGap.BriefLongerScaledOverlap
import all PowerGap.BriefLongerScaledRoom
import all PowerGap.BriefLongerScreenTerm
import all PowerGap.BriefLongerSelect
import all PowerGap.BriefLongerShellCost
import all PowerGap.BriefLongerSkewExpect
import all PowerGap.BriefLongerStableSum
import all PowerGap.BriefLongerStop
import all PowerGap.BriefLongerSymmetricDegree
import all PowerGap.BriefLongerTierFit
import all PowerGap.BriefLongerTierSchedule
import all PowerGap.BriefLongerTraceCost
import all PowerGap.BriefLongerTransposeBlocks
import all PowerGap.BriefLongerTripleTerms
import all PowerGap.BriefLongerTurnTolerance
import all PowerGap.BriefLongerTwoAscents
import all PowerGap.BriefLongerWeightedDerivative
import all PowerGap.BriefLongerWidth
import all PowerGap.BriefMatTensor
import all PowerGap.BriefNearScalar
import all PowerGap.BriefOpeningSafe
import all PowerGap.BriefOrbitExclusion
import all PowerGap.BriefOrderInterpolator
import all PowerGap.BriefOutputIntegral
import all PowerGap.BriefPaintSum
import all PowerGap.BriefPairMass
import all PowerGap.BriefPartialMotion
import all PowerGap.BriefPartialOverlap
import all PowerGap.BriefPhaseAverage
import all PowerGap.BriefPlaneCommon
import all PowerGap.BriefPowerCorrelation
import all PowerGap.BriefPowerSieve
import all PowerGap.BriefProjectedSkew
import all PowerGap.BriefProjectionCapture
import all PowerGap.BriefPulseCommutator
import all PowerGap.BriefRadialField
import all PowerGap.BriefRankBlock
import all PowerGap.BriefRankUpgrade
import all PowerGap.BriefRawFit
import all PowerGap.BriefRayScore
import all PowerGap.BriefRemovalBudget
import all PowerGap.BriefRowContraction
import all PowerGap.BriefScoreCost
import all PowerGap.BriefScoreOdds
import all PowerGap.BriefScoreRows
import all PowerGap.BriefScreenExistence
import all PowerGap.BriefScreenRow
import all PowerGap.BriefSeparateLists
import all PowerGap.BriefShieldedRule
import all PowerGap.BriefSignedNoise
import all PowerGap.BriefSixthLists
import all PowerGap.BriefSixthRemainder
import all PowerGap.BriefSixthTerms
import all PowerGap.BriefSliceBounds
import all PowerGap.BriefSlicePulse
import all PowerGap.BriefSliceWord
import all PowerGap.BriefSlotTest
import all PowerGap.BriefSmallInitial
import all PowerGap.BriefSparseProjection
import all PowerGap.BriefSpectralMinor
import all PowerGap.BriefSphericalCode
import all PowerGap.BriefSpreadRise
import all PowerGap.BriefSquareCount
import all PowerGap.BriefSteadyLedger
import all PowerGap.BriefSummandActions
import all PowerGap.BriefSummandCore
import all PowerGap.BriefSummandWindow
import all PowerGap.BriefSymLaw
import all PowerGap.BriefSymmetricDegree
import all PowerGap.BriefTermMass
import all PowerGap.BriefTermOuter
import all PowerGap.BriefTermPrice
import all PowerGap.BriefTermReject
import all PowerGap.BriefThreeSlots
import all PowerGap.BriefTierRemoval
import all PowerGap.BriefTraceClip
import all PowerGap.BriefTwiceInserts
import all PowerGap.BriefTwoAscents
import all PowerGap.BriefWalshFreeze
import all PowerGap.BriefWalshTags
import all PowerGap.BriefWeakScale
import all PowerGap.BriefWordTest
import all PowerGap.BriskAbelianScale
import all PowerGap.BriskAdaptiveStop
import all PowerGap.BriskAnchoredCover
import all PowerGap.BriskAngleSeparation
import all PowerGap.BriskArcPath
import all PowerGap.BriskArcRep
import all PowerGap.BriskArcWindow
import all PowerGap.BriskArrayWords
import all PowerGap.BriskBridgeRamsey
import all PowerGap.BriskBulkCycle
import all PowerGap.BriskCappedLoss
import all PowerGap.BriskCheapScreen
import all PowerGap.BriskCircleDeficit
import all PowerGap.BriskConjugateMoments
import all PowerGap.BriskCoreTrace
import all PowerGap.BriskCountingBlock
import all PowerGap.BriskCovariance
import all PowerGap.BriskDeepAdaptiveWord
import all PowerGap.BriskDeepArcStep
import all PowerGap.BriskDeepArcWindow
import all PowerGap.BriskDeepBalancedAdjoint
import all PowerGap.BriskDeepBalancedPieces
import all PowerGap.BriskDeepBiasedWord
import all PowerGap.BriskDeepCheapScreen
import all PowerGap.BriskDeepCircleKernel
import all PowerGap.BriskDeepCoreCluster
import all PowerGap.BriskDeepDesignAscent
import all PowerGap.BriskDeepDiagonalNorm
import all PowerGap.BriskDeepDiscAdvance
import all PowerGap.BriskDeepDiscOrders
import all PowerGap.BriskDeepDiscParseval
import all PowerGap.BriskDeepDiscReturnTail
import all PowerGap.BriskDeepDiscSlopes
import all PowerGap.BriskDeepDisjointProduct
import all PowerGap.BriskDeepEnergySpread
import all PowerGap.BriskDeepFieldLine
import all PowerGap.BriskDeepFieldReflection
import all PowerGap.BriskDeepFieldSquareRecord
import all PowerGap.BriskDeepFifthRemainder
import all PowerGap.BriskDeepFittedScale
import all PowerGap.BriskDeepFlatPair
import all PowerGap.BriskDeepGramDisplacement
import all PowerGap.BriskDeepGramTail
import all PowerGap.BriskDeepGramTarget
import all PowerGap.BriskDeepGramWeight
import all PowerGap.BriskDeepIncidentPurity
import all PowerGap.BriskDeepJoinedWeight
import all PowerGap.BriskDeepKernelBase
import all PowerGap.BriskDeepKernelCost
import all PowerGap.BriskDeepLocalRigidity
import all PowerGap.BriskDeepMaxPower
import all PowerGap.BriskDeepMeetingPairs
import all PowerGap.BriskDeepMixedDiagonal
import all PowerGap.BriskDeepMixedEntry
import all PowerGap.BriskDeepOneRemoval
import all PowerGap.BriskDeepOrbitExclusion
import all PowerGap.BriskDeepOrderInterpolator
import all PowerGap.BriskDeepPairBranch
import all PowerGap.BriskDeepPairSmallCost
import all PowerGap.BriskDeepPairedErrors
import all PowerGap.BriskDeepPartOrbit
import all PowerGap.BriskDeepPhaseCluster
import all PowerGap.BriskDeepPowerFilter
import all PowerGap.BriskDeepPrelude
import all PowerGap.BriskDeepProjectionCapture
import all PowerGap.BriskDeepRayScore
import all PowerGap.BriskDeepRealPhase
import all PowerGap.BriskDeepRecord
import all PowerGap.BriskDeepRectangularFactors
import all PowerGap.BriskDeepRegroupSlot
import all PowerGap.BriskDeepResponse
import all PowerGap.BriskDeepRootAverage
import all PowerGap.BriskDeepRotationMean
import all PowerGap.BriskDeepSampleSelection
import all PowerGap.BriskDeepScaledOverlap
import all PowerGap.BriskDeepScaledRoom
import all PowerGap.BriskDeepScreenTerm
import all PowerGap.BriskDeepSelect
import all PowerGap.BriskDeepShellCost
import all PowerGap.BriskDeepSkewExpect
import all PowerGap.BriskDeepStableSum
import all PowerGap.BriskDeepStop
import all PowerGap.BriskDeepSymmetricDegree
import all PowerGap.BriskDeepTierFit
import all PowerGap.BriskDeepTierSchedule
import all PowerGap.BriskDeepTraceCost
import all PowerGap.BriskDeepTransposeBlocks
import all PowerGap.BriskDeepTripleTerms
import all PowerGap.BriskDeepTurnTolerance
import all PowerGap.BriskDeepTwoAscents
import all PowerGap.BriskDeepWeightedDerivative
import all PowerGap.BriskDiagonalSum
import all PowerGap.BriskDiscComplex
import all PowerGap.BriskDiscRegular
import all PowerGap.BriskDiscReturnStart
import all PowerGap.BriskDiscShift
import all PowerGap.BriskFibreScore
import all PowerGap.BriskFieldColumn
import all PowerGap.BriskFifthVariance
import all PowerGap.BriskFirstMoment
import all PowerGap.BriskGaussianFour
import all PowerGap.BriskGramBulk
import all PowerGap.BriskGramCutoff
import all PowerGap.BriskGramMean
import all PowerGap.BriskGramOptionTrace
import all PowerGap.BriskGramTrace
import all PowerGap.BriskGramVacant
import all PowerGap.BriskJetRoom
import all PowerGap.BriskJetSeparation
import all PowerGap.BriskJoinedRule
import all PowerGap.BriskJointCluster
import all PowerGap.BriskKernelFlip
import all PowerGap.BriskKernelUnion
import all PowerGap.BriskLocalChunkCell
import all PowerGap.BriskLocalFitCount
import all PowerGap.BriskLocalLadder
import all PowerGap.BriskLocalProbes
import all PowerGap.BriskLongerAdaptiveWord
import all PowerGap.BriskLongerArcStep
import all PowerGap.BriskLongerArcWindow
import all PowerGap.BriskLongerBalancedAdjoint
import all PowerGap.BriskLongerBalancedPieces
import all PowerGap.BriskLongerBiasedWord
import all PowerGap.BriskLongerCheapScreen
import all PowerGap.BriskLongerCircleKernel
import all PowerGap.BriskLongerCoreCluster
import all PowerGap.BriskLongerDesignAscent
import all PowerGap.BriskLongerDiagonalNorm
import all PowerGap.BriskLongerDiscAdvance
import all PowerGap.BriskLongerDiscOrders
import all PowerGap.BriskLongerDiscParseval
import all PowerGap.BriskLongerDiscReturnTail
import all PowerGap.BriskLongerDiscSlopes
import all PowerGap.BriskLongerDisjointProduct
import all PowerGap.BriskLongerEnergySpread
import all PowerGap.BriskLongerFieldLine
import all PowerGap.BriskLongerFieldReflection
import all PowerGap.BriskLongerFieldSquareRecord
import all PowerGap.BriskLongerFifthRemainder
import all PowerGap.BriskLongerFittedScale
import all PowerGap.BriskLongerFlatPair
import all PowerGap.BriskLongerGramDisplacement
import all PowerGap.BriskLongerGramTail
import all PowerGap.BriskLongerGramTarget
import all PowerGap.BriskLongerGramWeight
import all PowerGap.BriskLongerIncidentPurity
import all PowerGap.BriskLongerJoinedWeight
import all PowerGap.BriskLongerKernelBase
import all PowerGap.BriskLongerKernelCost
import all PowerGap.BriskLongerLocalRigidity
import all PowerGap.BriskLongerMaxPower
import all PowerGap.BriskLongerMeetingPairs
import all PowerGap.BriskLongerMixedDiagonal
import all PowerGap.BriskLongerMixedEntry
import all PowerGap.BriskLongerOneRemoval
import all PowerGap.BriskLongerOrderInterpolator
import all PowerGap.BriskLongerPairBranch
import all PowerGap.BriskLongerPairSmallCost
import all PowerGap.BriskLongerPairedErrors
import all PowerGap.BriskLongerPartOrbit
import all PowerGap.BriskLongerPhaseCluster
import all PowerGap.BriskLongerPowerFilter
import all PowerGap.BriskLongerPrelude
import all PowerGap.BriskLongerProjectionCapture
import all PowerGap.BriskLongerRayScore
import all PowerGap.BriskLongerRealPhase
import all PowerGap.BriskLongerRecord
import all PowerGap.BriskLongerRectangularFactors
import all PowerGap.BriskLongerRegroupSlot
import all PowerGap.BriskLongerResponse
import all PowerGap.BriskLongerRootAverage
import all PowerGap.BriskLongerRotationMean
import all PowerGap.BriskLongerSampleSelection
import all PowerGap.BriskLongerScaledOverlap
import all PowerGap.BriskLongerScaledRoom
import all PowerGap.BriskLongerScreenTerm
import all PowerGap.BriskLongerSelect
import all PowerGap.BriskLongerShellCost
import all PowerGap.BriskLongerSkewExpect
import all PowerGap.BriskLongerStableSum
import all PowerGap.BriskLongerStop
import all PowerGap.BriskLongerSymmetricDegree
import all PowerGap.BriskLongerTierFit
import all PowerGap.BriskLongerTierSchedule
import all PowerGap.BriskLongerTraceCost
import all PowerGap.BriskLongerTransposeBlocks
import all PowerGap.BriskLongerTripleTerms
import all PowerGap.BriskLongerTurnTolerance
import all PowerGap.BriskLongerTwoAscents
import all PowerGap.BriskLongerWeightedDerivative
import all PowerGap.BriskLongerWidth
import all PowerGap.BriskMatTensor
import all PowerGap.BriskNearScalar
import all PowerGap.BriskOpeningWindow
import all PowerGap.BriskOrbitExclusion
import all PowerGap.BriskOrderInterpolator
import all PowerGap.BriskOutputIntegral
import all PowerGap.BriskPaintSum
import all PowerGap.BriskPairMass
import all PowerGap.BriskPartialMotion
import all PowerGap.BriskPartialOverlap
import all PowerGap.BriskPhaseAverage
import all PowerGap.BriskPlaneCommon
import all PowerGap.BriskPowerSieve
import all PowerGap.BriskProjectedSkew
import all PowerGap.BriskProjectionCapture
import all PowerGap.BriskPulseCommutator
import all PowerGap.BriskRadialField
import all PowerGap.BriskRankBlock
import all PowerGap.BriskRankUpgrade
import all PowerGap.BriskRawFit
import all PowerGap.BriskRayScore
import all PowerGap.BriskRemovalBudget
import all PowerGap.BriskRootFactors
import all PowerGap.BriskRowContraction
import all PowerGap.BriskScoreCost
import all PowerGap.BriskScoreOdds
import all PowerGap.BriskScoreRows
import all PowerGap.BriskScreenRow
import all PowerGap.BriskSeparateLists
import all PowerGap.BriskShieldedRule
import all PowerGap.BriskSignedNoise
import all PowerGap.BriskSixthLists
import all PowerGap.BriskSixthRemainder
import all PowerGap.BriskSixthTerms
import all PowerGap.BriskSliceAlign
import all PowerGap.BriskSliceComplex
import all PowerGap.BriskSliceFourth
import all PowerGap.BriskSlotTest
import all PowerGap.BriskSmallInitial
import all PowerGap.BriskSparseProjection
import all PowerGap.BriskSpectralMinor
import all PowerGap.BriskSphericalCode
import all PowerGap.BriskSpreadRise
import all PowerGap.BriskSquareCount
import all PowerGap.BriskSteadyLedger
import all PowerGap.BriskSummandActions
import all PowerGap.BriskSummandPopulation
import all PowerGap.BriskSummandTotal
import all PowerGap.BriskSymLaw
import all PowerGap.BriskSymmetricDegree
import all PowerGap.BriskTermBoth
import all PowerGap.BriskTermClock
import all PowerGap.BriskTermEnd
import all PowerGap.BriskTermPrice
import all PowerGap.BriskThreeSlots
import all PowerGap.BriskTierRemoval
import all PowerGap.BriskTwiceInserts
import all PowerGap.BriskTwoAscents
import all PowerGap.BriskWalshFreeze
import all PowerGap.BriskWalshTags
import all PowerGap.BriskWeakScale
import all PowerGap.BriskWindowPayments
import all PowerGap.BriskWordTest
import all PowerGap.ClosingBridgeStart
import all PowerGap.ClosingDeepAdaptiveWord
import all PowerGap.ClosingDeepArcStep
import all PowerGap.ClosingDeepArcWindow
import all PowerGap.ClosingDeepBalancedAdjoint
import all PowerGap.ClosingDeepBalancedPieces
import all PowerGap.ClosingDeepBiasedWord
import all PowerGap.ClosingDeepCheapScreen
import all PowerGap.ClosingDeepCircleKernel
import all PowerGap.ClosingDeepCoreCluster
import all PowerGap.ClosingDeepDesignAscent
import all PowerGap.ClosingDeepDiagonalNorm
import all PowerGap.ClosingDeepDiscAdvance
import all PowerGap.ClosingDeepDiscOrders
import all PowerGap.ClosingDeepDiscParseval
import all PowerGap.ClosingDeepDiscReturnTail
import all PowerGap.ClosingDeepDiscSlopes
import all PowerGap.ClosingDeepDisjointProduct
import all PowerGap.ClosingDeepEnergySpread
import all PowerGap.ClosingDeepFieldLine
import all PowerGap.ClosingDeepFieldReflection
import all PowerGap.ClosingDeepFieldSquareRecord
import all PowerGap.ClosingDeepFifthRemainder
import all PowerGap.ClosingDeepFittedScale
import all PowerGap.ClosingDeepFlatPair
import all PowerGap.ClosingDeepGramDisplacement
import all PowerGap.ClosingDeepGramTail
import all PowerGap.ClosingDeepGramTarget
import all PowerGap.ClosingDeepGramWeight
import all PowerGap.ClosingDeepIncidentPurity
import all PowerGap.ClosingDeepJoinedWeight
import all PowerGap.ClosingDeepKernelBase
import all PowerGap.ClosingDeepKernelCost
import all PowerGap.ClosingDeepLocalRigidity
import all PowerGap.ClosingDeepMaxPower
import all PowerGap.ClosingDeepMeetingPairs
import all PowerGap.ClosingDeepMixedDiagonal
import all PowerGap.ClosingDeepMixedEntry
import all PowerGap.ClosingDeepOneRemoval
import all PowerGap.ClosingDeepOrbitExclusion
import all PowerGap.ClosingDeepOrderInterpolator
import all PowerGap.ClosingDeepPairBranch
import all PowerGap.ClosingDeepPairSmallCost
import all PowerGap.ClosingDeepPairedErrors
import all PowerGap.ClosingDeepPartOrbit
import all PowerGap.ClosingDeepPhaseCluster
import all PowerGap.ClosingDeepPowerFilter
import all PowerGap.ClosingDeepPrelude
import all PowerGap.ClosingDeepProjectionCapture
import all PowerGap.ClosingDeepRayScore
import all PowerGap.ClosingDeepRealPhase
import all PowerGap.ClosingDeepRecord
import all PowerGap.ClosingDeepRectangularFactors
import all PowerGap.ClosingDeepRegroupSlot
import all PowerGap.ClosingDeepResponse
import all PowerGap.ClosingDeepRootAverage
import all PowerGap.ClosingDeepRotationMean
import all PowerGap.ClosingDeepSampleSelection
import all PowerGap.ClosingDeepScaledOverlap
import all PowerGap.ClosingDeepScaledRoom
import all PowerGap.ClosingDeepScreenTerm
import all PowerGap.ClosingDeepSelect
import all PowerGap.ClosingDeepShellCost
import all PowerGap.ClosingDeepSkewExpect
import all PowerGap.ClosingDeepStableSum
import all PowerGap.ClosingDeepStop
import all PowerGap.ClosingDeepSymmetricDegree
import all PowerGap.ClosingDeepTierFit
import all PowerGap.ClosingDeepTierSchedule
import all PowerGap.ClosingDeepTraceCost
import all PowerGap.ClosingDeepTransposeBlocks
import all PowerGap.ClosingDeepTripleTerms
import all PowerGap.ClosingDeepTurnTolerance
import all PowerGap.ClosingDeepTwoAscents
import all PowerGap.ClosingDeepWeightedDerivative
import all PowerGap.ClosingFifthVariance
import all PowerGap.ClosingFourthTrace
import all PowerGap.ClosingGapConflict
import all PowerGap.ClosingGapImages
import all PowerGap.ClosingGramMean
import all PowerGap.ClosingKernelLoss
import all PowerGap.ClosingLastPassAdaptiveWord
import all PowerGap.ClosingLastPassArcStep
import all PowerGap.ClosingLastPassArcWindow
import all PowerGap.ClosingLastPassBalancedAdjoint
import all PowerGap.ClosingLastPassBalancedPieces
import all PowerGap.ClosingLastPassBiasedWord
import all PowerGap.ClosingLastPassCheapScreen
import all PowerGap.ClosingLastPassCircleKernel
import all PowerGap.ClosingLastPassCoreCluster
import all PowerGap.ClosingLastPassDesignAscent
import all PowerGap.ClosingLastPassDiagonalNorm
import all PowerGap.ClosingLastPassDiscAdvance
import all PowerGap.ClosingLastPassDiscOrders
import all PowerGap.ClosingLastPassDiscParseval
import all PowerGap.ClosingLastPassDiscReturnTail
import all PowerGap.ClosingLastPassDiscSlopes
import all PowerGap.ClosingLastPassDisjointProduct
import all PowerGap.ClosingLastPassEnergySpread
import all PowerGap.ClosingLastPassFieldLine
import all PowerGap.ClosingLastPassFieldReflection
import all PowerGap.ClosingLastPassFieldSquareRecord
import all PowerGap.ClosingLastPassFifthRemainder
import all PowerGap.ClosingLastPassFittedScale
import all PowerGap.ClosingLastPassFlatPair
import all PowerGap.ClosingLastPassGramDisplacement
import all PowerGap.ClosingLastPassGramTail
import all PowerGap.ClosingLastPassGramTarget
import all PowerGap.ClosingLastPassGramWeight
import all PowerGap.ClosingLastPassIncidentPurity
import all PowerGap.ClosingLastPassJoinedWeight
import all PowerGap.ClosingLastPassKernelBase
import all PowerGap.ClosingLastPassKernelCost
import all PowerGap.ClosingLastPassLocalRigidity
import all PowerGap.ClosingLastPassMaxPower
import all PowerGap.ClosingLastPassMeetingPairs
import all PowerGap.ClosingLastPassMixedDiagonal
import all PowerGap.ClosingLastPassMixedEntry
import all PowerGap.ClosingLastPassOneRemoval
import all PowerGap.ClosingLastPassOrbitExclusion
import all PowerGap.ClosingLastPassOrderInterpolator
import all PowerGap.ClosingLastPassPairBranch
import all PowerGap.ClosingLastPassPairSmallCost
import all PowerGap.ClosingLastPassPairedErrors
import all PowerGap.ClosingLastPassPartOrbit
import all PowerGap.ClosingLastPassPhaseCluster
import all PowerGap.ClosingLastPassPowerFilter
import all PowerGap.ClosingLastPassPrelude
import all PowerGap.ClosingLastPassProjectionCapture
import all PowerGap.ClosingLastPassRayScore
import all PowerGap.ClosingLastPassRealPhase
import all PowerGap.ClosingLastPassRecord
import all PowerGap.ClosingLastPassRectangularFactors
import all PowerGap.ClosingLastPassRegroupSlot
import all PowerGap.ClosingLastPassResponse
import all PowerGap.ClosingLastPassRootAverage
import all PowerGap.ClosingLastPassRotationMean
import all PowerGap.ClosingLastPassSampleSelection
import all PowerGap.ClosingLastPassScaledOverlap
import all PowerGap.ClosingLastPassScaledRoom
import all PowerGap.ClosingLastPassScreenTerm
import all PowerGap.ClosingLastPassSelect
import all PowerGap.ClosingLastPassShellCost
import all PowerGap.ClosingLastPassSkewExpect
import all PowerGap.ClosingLastPassStableSum
import all PowerGap.ClosingLastPassStop
import all PowerGap.ClosingLastPassSymmetricDegree
import all PowerGap.ClosingLastPassTierFit
import all PowerGap.ClosingLastPassTierSchedule
import all PowerGap.ClosingLastPassTraceCost
import all PowerGap.ClosingLastPassTransposeBlocks
import all PowerGap.ClosingLastPassTripleTerms
import all PowerGap.ClosingLastPassTurnTolerance
import all PowerGap.ClosingLastPassTwoAscents
import all PowerGap.ClosingLastPassWeightedDerivative
import all PowerGap.ClosingLineFit
import all PowerGap.ClosingMatTensor
import all PowerGap.ClosingOpeningOrbit
import all PowerGap.ClosingPaintSum
import all PowerGap.ClosingPartialOverlap
import all PowerGap.ClosingPaymentChoices
import all PowerGap.ClosingRowContraction
import all PowerGap.ClosingScoreRoom
import all PowerGap.ClosingScreenRank
import all PowerGap.ClosingSecondAscent
import all PowerGap.ClosingSeparateLists
import all PowerGap.ClosingSixthLists
import all PowerGap.ClosingSixthRemainder
import all PowerGap.ClosingSixthTerms
import all PowerGap.ClosingSliceEntries
import all PowerGap.ClosingSliceSlots
import all PowerGap.ClosingSummandNoStart
import all PowerGap.ClosingTermAllClose
import all PowerGap.ClosingTermCount
import all PowerGap.ClosingTermTolls
import all PowerGap.ClosingThreeSlots
import all PowerGap.CompactAbelianScale
import all PowerGap.CompactAdaptiveStop
import all PowerGap.CompactAnchoredCover
import all PowerGap.CompactAngleSeparation
import all PowerGap.CompactArcPath
import all PowerGap.CompactArcRep
import all PowerGap.CompactArcWindow
import all PowerGap.CompactArrayWords
import all PowerGap.CompactBridgeRamsey
import all PowerGap.CompactBulkCycle
import all PowerGap.CompactCappedLoss
import all PowerGap.CompactCheapScreen
import all PowerGap.CompactCircleDeficit
import all PowerGap.CompactConjugateMoments
import all PowerGap.CompactCoreTrace
import all PowerGap.CompactCountingBlock
import all PowerGap.CompactCovariance
import all PowerGap.CompactDeepAdaptiveWord
import all PowerGap.CompactDeepArcStep
import all PowerGap.CompactDeepArcWindow
import all PowerGap.CompactDeepBalancedAdjoint
import all PowerGap.CompactDeepBalancedPieces
import all PowerGap.CompactDeepBiasedWord
import all PowerGap.CompactDeepCheapScreen
import all PowerGap.CompactDeepCircleKernel
import all PowerGap.CompactDeepCoreCluster
import all PowerGap.CompactDeepDesignAscent
import all PowerGap.CompactDeepDiagonalNorm
import all PowerGap.CompactDeepDiscAdvance
import all PowerGap.CompactDeepDiscOrders
import all PowerGap.CompactDeepDiscParseval
import all PowerGap.CompactDeepDiscReturnTail
import all PowerGap.CompactDeepDiscSlopes
import all PowerGap.CompactDeepDisjointProduct
import all PowerGap.CompactDeepEnergySpread
import all PowerGap.CompactDeepFieldLine
import all PowerGap.CompactDeepFieldReflection
import all PowerGap.CompactDeepFieldSquareRecord
import all PowerGap.CompactDeepFifthRemainder
import all PowerGap.CompactDeepFittedScale
import all PowerGap.CompactDeepFlatPair
import all PowerGap.CompactDeepGramDisplacement
import all PowerGap.CompactDeepGramTail
import all PowerGap.CompactDeepGramTarget
import all PowerGap.CompactDeepGramWeight
import all PowerGap.CompactDeepIncidentPurity
import all PowerGap.CompactDeepJoinedWeight
import all PowerGap.CompactDeepKernelBase
import all PowerGap.CompactDeepKernelCost
import all PowerGap.CompactDeepLocalRigidity
import all PowerGap.CompactDeepMaxPower
import all PowerGap.CompactDeepMeetingPairs
import all PowerGap.CompactDeepMixedDiagonal
import all PowerGap.CompactDeepMixedEntry
import all PowerGap.CompactDeepOneRemoval
import all PowerGap.CompactDeepOrbitExclusion
import all PowerGap.CompactDeepOrderInterpolator
import all PowerGap.CompactDeepPairBranch
import all PowerGap.CompactDeepPairSmallCost
import all PowerGap.CompactDeepPairedErrors
import all PowerGap.CompactDeepPartOrbit
import all PowerGap.CompactDeepPhaseCluster
import all PowerGap.CompactDeepPowerFilter
import all PowerGap.CompactDeepPrelude
import all PowerGap.CompactDeepProjectionCapture
import all PowerGap.CompactDeepRayScore
import all PowerGap.CompactDeepRealPhase
import all PowerGap.CompactDeepRecord
import all PowerGap.CompactDeepRectangularFactors
import all PowerGap.CompactDeepRegroupSlot
import all PowerGap.CompactDeepResponse
import all PowerGap.CompactDeepRootAverage
import all PowerGap.CompactDeepRotationMean
import all PowerGap.CompactDeepSampleSelection
import all PowerGap.CompactDeepScaledOverlap
import all PowerGap.CompactDeepScaledRoom
import all PowerGap.CompactDeepScreenTerm
import all PowerGap.CompactDeepSelect
import all PowerGap.CompactDeepShellCost
import all PowerGap.CompactDeepSkewExpect
import all PowerGap.CompactDeepStableSum
import all PowerGap.CompactDeepStop
import all PowerGap.CompactDeepSymmetricDegree
import all PowerGap.CompactDeepTierFit
import all PowerGap.CompactDeepTierSchedule
import all PowerGap.CompactDeepTraceCost
import all PowerGap.CompactDeepTransposeBlocks
import all PowerGap.CompactDeepTripleTerms
import all PowerGap.CompactDeepTurnTolerance
import all PowerGap.CompactDeepTwoAscents
import all PowerGap.CompactDeepWeightedDerivative
import all PowerGap.CompactDiagonalSum
import all PowerGap.CompactDiscComplex
import all PowerGap.CompactDiscRegular
import all PowerGap.CompactDiscReturnStart
import all PowerGap.CompactDiscShift
import all PowerGap.CompactFibreScore
import all PowerGap.CompactFieldColumn
import all PowerGap.CompactFifthVariance
import all PowerGap.CompactFirstMoment
import all PowerGap.CompactGaussianFour
import all PowerGap.CompactGramBulk
import all PowerGap.CompactGramCutoff
import all PowerGap.CompactGramMean
import all PowerGap.CompactGramOptionTrace
import all PowerGap.CompactGramTrace
import all PowerGap.CompactGramVacant
import all PowerGap.CompactJetRoom
import all PowerGap.CompactJetSeparation
import all PowerGap.CompactJoinedRule
import all PowerGap.CompactJointCluster
import all PowerGap.CompactKernelFlip
import all PowerGap.CompactKernelUnion
import all PowerGap.CompactLocalChunkCell
import all PowerGap.CompactLocalFitCount
import all PowerGap.CompactLocalLadder
import all PowerGap.CompactLocalProbes
import all PowerGap.CompactLongerAdaptiveWord
import all PowerGap.CompactLongerArcStep
import all PowerGap.CompactLongerArcWindow
import all PowerGap.CompactLongerBalancedAdjoint
import all PowerGap.CompactLongerBalancedPieces
import all PowerGap.CompactLongerBiasedWord
import all PowerGap.CompactLongerCheapScreen
import all PowerGap.CompactLongerCircleKernel
import all PowerGap.CompactLongerCoreCluster
import all PowerGap.CompactLongerDesignAscent
import all PowerGap.CompactLongerDiagonalNorm
import all PowerGap.CompactLongerDiscAdvance
import all PowerGap.CompactLongerDiscOrders
import all PowerGap.CompactLongerDiscParseval
import all PowerGap.CompactLongerDiscReturnTail
import all PowerGap.CompactLongerDiscSlopes
import all PowerGap.CompactLongerDisjointProduct
import all PowerGap.CompactLongerEnergySpread
import all PowerGap.CompactLongerFieldLine
import all PowerGap.CompactLongerFieldReflection
import all PowerGap.CompactLongerFieldSquareRecord
import all PowerGap.CompactLongerFifthRemainder
import all PowerGap.CompactLongerFittedScale
import all PowerGap.CompactLongerFlatPair
import all PowerGap.CompactLongerGramDisplacement
import all PowerGap.CompactLongerGramTail
import all PowerGap.CompactLongerGramTarget
import all PowerGap.CompactLongerGramWeight
import all PowerGap.CompactLongerIncidentPurity
import all PowerGap.CompactLongerJoinedWeight
import all PowerGap.CompactLongerKernelBase
import all PowerGap.CompactLongerKernelCost
import all PowerGap.CompactLongerLocalRigidity
import all PowerGap.CompactLongerMaxPower
import all PowerGap.CompactLongerMeetingPairs
import all PowerGap.CompactLongerMixedDiagonal
import all PowerGap.CompactLongerMixedEntry
import all PowerGap.CompactLongerOneRemoval
import all PowerGap.CompactLongerOrderInterpolator
import all PowerGap.CompactLongerPairBranch
import all PowerGap.CompactLongerPairSmallCost
import all PowerGap.CompactLongerPairedErrors
import all PowerGap.CompactLongerPartOrbit
import all PowerGap.CompactLongerPhaseCluster
import all PowerGap.CompactLongerPowerFilter
import all PowerGap.CompactLongerPrelude
import all PowerGap.CompactLongerProjectionCapture
import all PowerGap.CompactLongerRayScore
import all PowerGap.CompactLongerRealPhase
import all PowerGap.CompactLongerRecord
import all PowerGap.CompactLongerRectangularFactors
import all PowerGap.CompactLongerRegroupSlot
import all PowerGap.CompactLongerResponse
import all PowerGap.CompactLongerRootAverage
import all PowerGap.CompactLongerRotationMean
import all PowerGap.CompactLongerSampleSelection
import all PowerGap.CompactLongerScaledOverlap
import all PowerGap.CompactLongerScaledRoom
import all PowerGap.CompactLongerScreenTerm
import all PowerGap.CompactLongerSelect
import all PowerGap.CompactLongerShellCost
import all PowerGap.CompactLongerSkewExpect
import all PowerGap.CompactLongerStableSum
import all PowerGap.CompactLongerStop
import all PowerGap.CompactLongerSymmetricDegree
import all PowerGap.CompactLongerTierFit
import all PowerGap.CompactLongerTierSchedule
import all PowerGap.CompactLongerTraceCost
import all PowerGap.CompactLongerTransposeBlocks
import all PowerGap.CompactLongerTripleTerms
import all PowerGap.CompactLongerTurnTolerance
import all PowerGap.CompactLongerTwoAscents
import all PowerGap.CompactLongerWeightedDerivative
import all PowerGap.CompactLongerWidth
import all PowerGap.CompactMatTensor
import all PowerGap.CompactNearScalar
import all PowerGap.CompactOpeningWindow
import all PowerGap.CompactOrbitExclusion
import all PowerGap.CompactOrderInterpolator
import all PowerGap.CompactOutputIntegral
import all PowerGap.CompactPaintSum
import all PowerGap.CompactPairMass
import all PowerGap.CompactPartialMotion
import all PowerGap.CompactPartialOverlap
import all PowerGap.CompactPhaseAverage
import all PowerGap.CompactPlaneCommon
import all PowerGap.CompactPowerSieve
import all PowerGap.CompactProjectedSkew
import all PowerGap.CompactProjectionCapture
import all PowerGap.CompactPulseCommutator
import all PowerGap.CompactRadialField
import all PowerGap.CompactRankBlock
import all PowerGap.CompactRankUpgrade
import all PowerGap.CompactRawFit
import all PowerGap.CompactRayScore
import all PowerGap.CompactRemovalBudget
import all PowerGap.CompactRootFactors
import all PowerGap.CompactRowContraction
import all PowerGap.CompactScoreCost
import all PowerGap.CompactScoreOdds
import all PowerGap.CompactScoreRows
import all PowerGap.CompactScreenRow
import all PowerGap.CompactSeparateLists
import all PowerGap.CompactShieldedRule
import all PowerGap.CompactSignedNoise
import all PowerGap.CompactSixthLists
import all PowerGap.CompactSixthRemainder
import all PowerGap.CompactSixthTerms
import all PowerGap.CompactSliceAlign
import all PowerGap.CompactSliceComplex
import all PowerGap.CompactSliceFourth
import all PowerGap.CompactSlotTest
import all PowerGap.CompactSmallInitial
import all PowerGap.CompactSparseProjection
import all PowerGap.CompactSpectralMinor
import all PowerGap.CompactSphericalCode
import all PowerGap.CompactSpreadRise
import all PowerGap.CompactSquareCount
import all PowerGap.CompactSteadyLedger
import all PowerGap.CompactSummandActions
import all PowerGap.CompactSummandPopulation
import all PowerGap.CompactSummandTotal
import all PowerGap.CompactSymLaw
import all PowerGap.CompactSymmetricDegree
import all PowerGap.CompactTermBoth
import all PowerGap.CompactTermClock
import all PowerGap.CompactTermEnd
import all PowerGap.CompactTermPrice
import all PowerGap.CompactThreeSlots
import all PowerGap.CompactTierRemoval
import all PowerGap.CompactTwiceInserts
import all PowerGap.CompactTwoAscents
import all PowerGap.CompactWalshFreeze
import all PowerGap.CompactWalshTags
import all PowerGap.CompactWeakScale
import all PowerGap.CompactWindowPayments
import all PowerGap.CompactWordTest
import all PowerGap.DensityRescale
import all PowerGap.FasterBridgeStart
import all PowerGap.FasterDeepAdaptiveWord
import all PowerGap.FasterDeepArcStep
import all PowerGap.FasterDeepArcWindow
import all PowerGap.FasterDeepBalancedAdjoint
import all PowerGap.FasterDeepBalancedPieces
import all PowerGap.FasterDeepBiasedWord
import all PowerGap.FasterDeepCheapScreen
import all PowerGap.FasterDeepCircleKernel
import all PowerGap.FasterDeepCoreCluster
import all PowerGap.FasterDeepDesignAscent
import all PowerGap.FasterDeepDiagonalNorm
import all PowerGap.FasterDeepDiscAdvance
import all PowerGap.FasterDeepDiscOrders
import all PowerGap.FasterDeepDiscParseval
import all PowerGap.FasterDeepDiscReturnTail
import all PowerGap.FasterDeepDiscSlopes
import all PowerGap.FasterDeepDisjointProduct
import all PowerGap.FasterDeepEnergySpread
import all PowerGap.FasterDeepFieldLine
import all PowerGap.FasterDeepFieldReflection
import all PowerGap.FasterDeepFieldSquareRecord
import all PowerGap.FasterDeepFifthRemainder
import all PowerGap.FasterDeepFittedScale
import all PowerGap.FasterDeepFlatPair
import all PowerGap.FasterDeepGramDisplacement
import all PowerGap.FasterDeepGramTail
import all PowerGap.FasterDeepGramTarget
import all PowerGap.FasterDeepGramWeight
import all PowerGap.FasterDeepIncidentPurity
import all PowerGap.FasterDeepJoinedWeight
import all PowerGap.FasterDeepKernelBase
import all PowerGap.FasterDeepKernelCost
import all PowerGap.FasterDeepLocalRigidity
import all PowerGap.FasterDeepMaxPower
import all PowerGap.FasterDeepMeetingPairs
import all PowerGap.FasterDeepMixedDiagonal
import all PowerGap.FasterDeepMixedEntry
import all PowerGap.FasterDeepOneRemoval
import all PowerGap.FasterDeepOrbitExclusion
import all PowerGap.FasterDeepOrderInterpolator
import all PowerGap.FasterDeepPairBranch
import all PowerGap.FasterDeepPairSmallCost
import all PowerGap.FasterDeepPairedErrors
import all PowerGap.FasterDeepPartOrbit
import all PowerGap.FasterDeepPhaseCluster
import all PowerGap.FasterDeepPowerFilter
import all PowerGap.FasterDeepPrelude
import all PowerGap.FasterDeepProjectionCapture
import all PowerGap.FasterDeepRayScore
import all PowerGap.FasterDeepRealPhase
import all PowerGap.FasterDeepRecord
import all PowerGap.FasterDeepRectangularFactors
import all PowerGap.FasterDeepRegroupSlot
import all PowerGap.FasterDeepResponse
import all PowerGap.FasterDeepRootAverage
import all PowerGap.FasterDeepRotationMean
import all PowerGap.FasterDeepSampleSelection
import all PowerGap.FasterDeepScaledOverlap
import all PowerGap.FasterDeepScaledRoom
import all PowerGap.FasterDeepScreenTerm
import all PowerGap.FasterDeepSelect
import all PowerGap.FasterDeepShellCost
import all PowerGap.FasterDeepSkewExpect
import all PowerGap.FasterDeepStableSum
import all PowerGap.FasterDeepStop
import all PowerGap.FasterDeepSymmetricDegree
import all PowerGap.FasterDeepTierFit
import all PowerGap.FasterDeepTierSchedule
import all PowerGap.FasterDeepTraceCost
import all PowerGap.FasterDeepTransposeBlocks
import all PowerGap.FasterDeepTripleTerms
import all PowerGap.FasterDeepTurnTolerance
import all PowerGap.FasterDeepTwoAscents
import all PowerGap.FasterDeepWeightedDerivative
import all PowerGap.FasterFifthVariance
import all PowerGap.FasterFourthTrace
import all PowerGap.FasterGapConflict
import all PowerGap.FasterGapImages
import all PowerGap.FasterGramMean
import all PowerGap.FasterKernelLoss
import all PowerGap.FasterLastPassAdaptiveWord
import all PowerGap.FasterLastPassArcStep
import all PowerGap.FasterLastPassArcWindow
import all PowerGap.FasterLastPassBalancedAdjoint
import all PowerGap.FasterLastPassBalancedPieces
import all PowerGap.FasterLastPassBiasedWord
import all PowerGap.FasterLastPassCheapScreen
import all PowerGap.FasterLastPassCircleKernel
import all PowerGap.FasterLastPassCoreCluster
import all PowerGap.FasterLastPassDesignAscent
import all PowerGap.FasterLastPassDiagonalNorm
import all PowerGap.FasterLastPassDiscAdvance
import all PowerGap.FasterLastPassDiscOrders
import all PowerGap.FasterLastPassDiscParseval
import all PowerGap.FasterLastPassDiscReturnTail
import all PowerGap.FasterLastPassDiscSlopes
import all PowerGap.FasterLastPassDisjointProduct
import all PowerGap.FasterLastPassEnergySpread
import all PowerGap.FasterLastPassFieldLine
import all PowerGap.FasterLastPassFieldReflection
import all PowerGap.FasterLastPassFieldSquareRecord
import all PowerGap.FasterLastPassFifthRemainder
import all PowerGap.FasterLastPassFittedScale
import all PowerGap.FasterLastPassFlatPair
import all PowerGap.FasterLastPassGramDisplacement
import all PowerGap.FasterLastPassGramTail
import all PowerGap.FasterLastPassGramTarget
import all PowerGap.FasterLastPassGramWeight
import all PowerGap.FasterLastPassIncidentPurity
import all PowerGap.FasterLastPassJoinedWeight
import all PowerGap.FasterLastPassKernelBase
import all PowerGap.FasterLastPassKernelCost
import all PowerGap.FasterLastPassLocalRigidity
import all PowerGap.FasterLastPassMaxPower
import all PowerGap.FasterLastPassMeetingPairs
import all PowerGap.FasterLastPassMixedDiagonal
import all PowerGap.FasterLastPassMixedEntry
import all PowerGap.FasterLastPassOneRemoval
import all PowerGap.FasterLastPassOrbitExclusion
import all PowerGap.FasterLastPassOrderInterpolator
import all PowerGap.FasterLastPassPairBranch
import all PowerGap.FasterLastPassPairSmallCost
import all PowerGap.FasterLastPassPairedErrors
import all PowerGap.FasterLastPassPartOrbit
import all PowerGap.FasterLastPassPhaseCluster
import all PowerGap.FasterLastPassPowerFilter
import all PowerGap.FasterLastPassPrelude
import all PowerGap.FasterLastPassProjectionCapture
import all PowerGap.FasterLastPassRayScore
import all PowerGap.FasterLastPassRealPhase
import all PowerGap.FasterLastPassRecord
import all PowerGap.FasterLastPassRectangularFactors
import all PowerGap.FasterLastPassRegroupSlot
import all PowerGap.FasterLastPassResponse
import all PowerGap.FasterLastPassRootAverage
import all PowerGap.FasterLastPassRotationMean
import all PowerGap.FasterLastPassSampleSelection
import all PowerGap.FasterLastPassScaledOverlap
import all PowerGap.FasterLastPassScaledRoom
import all PowerGap.FasterLastPassScreenTerm
import all PowerGap.FasterLastPassSelect
import all PowerGap.FasterLastPassShellCost
import all PowerGap.FasterLastPassSkewExpect
import all PowerGap.FasterLastPassStableSum
import all PowerGap.FasterLastPassStop
import all PowerGap.FasterLastPassSymmetricDegree
import all PowerGap.FasterLastPassTierFit
import all PowerGap.FasterLastPassTierSchedule
import all PowerGap.FasterLastPassTraceCost
import all PowerGap.FasterLastPassTransposeBlocks
import all PowerGap.FasterLastPassTripleTerms
import all PowerGap.FasterLastPassTurnTolerance
import all PowerGap.FasterLastPassTwoAscents
import all PowerGap.FasterLastPassWeightedDerivative
import all PowerGap.FasterLineFit
import all PowerGap.FasterMatTensor
import all PowerGap.FasterOpeningOrbit
import all PowerGap.FasterPaintSum
import all PowerGap.FasterPartialOverlap
import all PowerGap.FasterPaymentChoices
import all PowerGap.FasterRowContraction
import all PowerGap.FasterScoreRoom
import all PowerGap.FasterScreenRank
import all PowerGap.FasterSecondAscent
import all PowerGap.FasterSeparateLists
import all PowerGap.FasterSixthLists
import all PowerGap.FasterSixthRemainder
import all PowerGap.FasterSixthTerms
import all PowerGap.FasterSliceEntries
import all PowerGap.FasterSliceSlots
import all PowerGap.FasterSummandNoStart
import all PowerGap.FasterTermAllClose
import all PowerGap.FasterTermCount
import all PowerGap.FasterTermTolls
import all PowerGap.FasterThreeSlots
import all PowerGap.FineAbelianScale
import all PowerGap.FineAdaptiveStop
import all PowerGap.FineAnchoredCover
import all PowerGap.FineAngleSeparation
import all PowerGap.FineArcPath
import all PowerGap.FineArcRep
import all PowerGap.FineArcWindow
import all PowerGap.FineArrayWords
import all PowerGap.FineBridgeRamsey
import all PowerGap.FineBulkCycle
import all PowerGap.FineCappedLoss
import all PowerGap.FineCircleDeficit
import all PowerGap.FineConjugateMoments
import all PowerGap.FineCoreCover
import all PowerGap.FineCoreTrace
import all PowerGap.FineCountingBlock
import all PowerGap.FineCovariance
import all PowerGap.FineCutSets
import all PowerGap.FineDiagonalSum
import all PowerGap.FineDiscComplex
import all PowerGap.FineDiscRegular
import all PowerGap.FineDiscReturnStart
import all PowerGap.FineDiscShift
import all PowerGap.FineEndWeight
import all PowerGap.FineFibreScore
import all PowerGap.FineFieldColumn
import all PowerGap.FineFirstMoment
import all PowerGap.FineFixedRange
import all PowerGap.FineFourCap
import all PowerGap.FineGaussianFour
import all PowerGap.FineGcdCost
import all PowerGap.FineGramBulk
import all PowerGap.FineGramCutoff
import all PowerGap.FineGramOptionTrace
import all PowerGap.FineGramTrace
import all PowerGap.FineGramVacant
import all PowerGap.FineJetRoom
import all PowerGap.FineJetSeparation
import all PowerGap.FineJoinedRule
import all PowerGap.FineJointCluster
import all PowerGap.FineKernelFlip
import all PowerGap.FineKernelUnion
import all PowerGap.FineLocalChunkCell
import all PowerGap.FineLocalFitCount
import all PowerGap.FineLocalLadder
import all PowerGap.FineLocalProbes
import all PowerGap.FineLongerAdaptiveWord
import all PowerGap.FineLongerArcStep
import all PowerGap.FineLongerArcWindow
import all PowerGap.FineLongerBalancedAdjoint
import all PowerGap.FineLongerBalancedPieces
import all PowerGap.FineLongerBiasedWord
import all PowerGap.FineLongerCheapScreen
import all PowerGap.FineLongerCircleKernel
import all PowerGap.FineLongerCoreCluster
import all PowerGap.FineLongerDesignAscent
import all PowerGap.FineLongerDiagonalNorm
import all PowerGap.FineLongerDiscAdvance
import all PowerGap.FineLongerDiscOrders
import all PowerGap.FineLongerDiscParseval
import all PowerGap.FineLongerDiscReturnTail
import all PowerGap.FineLongerDiscSlopes
import all PowerGap.FineLongerDisjointProduct
import all PowerGap.FineLongerEnergySpread
import all PowerGap.FineLongerFieldLine
import all PowerGap.FineLongerFieldReflection
import all PowerGap.FineLongerFieldSquareRecord
import all PowerGap.FineLongerFifthRemainder
import all PowerGap.FineLongerFittedScale
import all PowerGap.FineLongerFlatPair
import all PowerGap.FineLongerGramDisplacement
import all PowerGap.FineLongerGramTail
import all PowerGap.FineLongerGramTarget
import all PowerGap.FineLongerGramWeight
import all PowerGap.FineLongerIncidentPurity
import all PowerGap.FineLongerJoinedWeight
import all PowerGap.FineLongerKernelBase
import all PowerGap.FineLongerKernelCost
import all PowerGap.FineLongerLocalRigidity
import all PowerGap.FineLongerMaxPower
import all PowerGap.FineLongerMeetingPairs
import all PowerGap.FineLongerMixedDiagonal
import all PowerGap.FineLongerMixedEntry
import all PowerGap.FineLongerOneRemoval
import all PowerGap.FineLongerOrbitExclusion
import all PowerGap.FineLongerOrderInterpolator
import all PowerGap.FineLongerPairBranch
import all PowerGap.FineLongerPairSmallCost
import all PowerGap.FineLongerPairedErrors
import all PowerGap.FineLongerPartOrbit
import all PowerGap.FineLongerPhaseCluster
import all PowerGap.FineLongerPowerFilter
import all PowerGap.FineLongerPrelude
import all PowerGap.FineLongerProjectionCapture
import all PowerGap.FineLongerRayScore
import all PowerGap.FineLongerRealPhase
import all PowerGap.FineLongerRecord
import all PowerGap.FineLongerRectangularFactors
import all PowerGap.FineLongerRegroupSlot
import all PowerGap.FineLongerResponse
import all PowerGap.FineLongerRootAverage
import all PowerGap.FineLongerRotationMean
import all PowerGap.FineLongerSampleSelection
import all PowerGap.FineLongerScaledOverlap
import all PowerGap.FineLongerScaledRoom
import all PowerGap.FineLongerScreenTerm
import all PowerGap.FineLongerSelect
import all PowerGap.FineLongerShellCost
import all PowerGap.FineLongerSkewExpect
import all PowerGap.FineLongerStableSum
import all PowerGap.FineLongerStop
import all PowerGap.FineLongerSymmetricDegree
import all PowerGap.FineLongerTierFit
import all PowerGap.FineLongerTierSchedule
import all PowerGap.FineLongerTraceCost
import all PowerGap.FineLongerTransposeBlocks
import all PowerGap.FineLongerTripleTerms
import all PowerGap.FineLongerTurnTolerance
import all PowerGap.FineLongerTwoAscents
import all PowerGap.FineLongerWeightedDerivative
import all PowerGap.FineLongerWidth
import all PowerGap.FineMatFrame
import all PowerGap.FineNearScalar
import all PowerGap.FineOrbitExclusion
import all PowerGap.FineOrbitRestart
import all PowerGap.FineOrderInterpolator
import all PowerGap.FineOutputIntegral
import all PowerGap.FinePaddedEnergy
import all PowerGap.FinePaintEnergy
import all PowerGap.FinePairMass
import all PowerGap.FinePartialMotion
import all PowerGap.FinePhaseAverage
import all PowerGap.FinePilotAdaptiveWord
import all PowerGap.FinePilotArcStep
import all PowerGap.FinePilotArcWindow
import all PowerGap.FinePilotBalancedAdjoint
import all PowerGap.FinePilotBalancedPieces
import all PowerGap.FinePilotBiasedWord
import all PowerGap.FinePilotCheapScreen
import all PowerGap.FinePilotCircleKernel
import all PowerGap.FinePilotCoreCluster
import all PowerGap.FinePilotDesignAscent
import all PowerGap.FinePilotDiagonalNorm
import all PowerGap.FinePilotDiscAdvance
import all PowerGap.FinePilotDiscOrders
import all PowerGap.FinePilotDiscParseval
import all PowerGap.FinePilotDiscReturnTail
import all PowerGap.FinePilotDiscSlopes
import all PowerGap.FinePilotDisjointProduct
import all PowerGap.FinePilotEnergySpread
import all PowerGap.FinePilotFieldLine
import all PowerGap.FinePilotFieldReflection
import all PowerGap.FinePilotFieldSquareRecord
import all PowerGap.FinePilotFifthRemainder
import all PowerGap.FinePilotFittedScale
import all PowerGap.FinePilotFlatPair
import all PowerGap.FinePilotGramDisplacement
import all PowerGap.FinePilotGramTail
import all PowerGap.FinePilotGramTarget
import all PowerGap.FinePilotGramWeight
import all PowerGap.FinePilotIncidentPurity
import all PowerGap.FinePilotJoinedWeight
import all PowerGap.FinePilotKernelBase
import all PowerGap.FinePilotKernelCost
import all PowerGap.FinePilotLocalRigidity
import all PowerGap.FinePilotMaxPower
import all PowerGap.FinePilotMeetingPairs
import all PowerGap.FinePilotMixedDiagonal
import all PowerGap.FinePilotMixedEntry
import all PowerGap.FinePilotOneRemoval
import all PowerGap.FinePilotOrderInterpolator
import all PowerGap.FinePilotPairBranch
import all PowerGap.FinePilotPairSmallCost
import all PowerGap.FinePilotPairedErrors
import all PowerGap.FinePilotPartOrbit
import all PowerGap.FinePilotPhaseCluster
import all PowerGap.FinePilotPowerFilter
import all PowerGap.FinePilotProjectionCapture
import all PowerGap.FinePilotRayScore
import all PowerGap.FinePilotRealPhase
import all PowerGap.FinePilotRecord
import all PowerGap.FinePilotRectangularFactors
import all PowerGap.FinePilotRegroupSlot
import all PowerGap.FinePilotResponse
import all PowerGap.FinePilotRootAverage
import all PowerGap.FinePilotRotationMean
import all PowerGap.FinePilotSampleSelection
import all PowerGap.FinePilotScaledOverlap
import all PowerGap.FinePilotScaledRoom
import all PowerGap.FinePilotScreenTerm
import all PowerGap.FinePilotShellCost
import all PowerGap.FinePilotSkewExpect
import all PowerGap.FinePilotStableSum
import all PowerGap.FinePilotSymmetricDegree
import all PowerGap.FinePilotTierFit
import all PowerGap.FinePilotTierSchedule
import all PowerGap.FinePilotTraceCost
import all PowerGap.FinePilotTransposeBlocks
import all PowerGap.FinePilotTripleTerms
import all PowerGap.FinePilotTurnTolerance
import all PowerGap.FinePilotTwoAscents
import all PowerGap.FinePilotWeightedDerivative
import all PowerGap.FinePlaneCommon
import all PowerGap.FinePowerSieve
import all PowerGap.FineProjectedSkew
import all PowerGap.FineProjectionCapture
import all PowerGap.FinePulseCommutator
import all PowerGap.FineQuadMean
import all PowerGap.FineRadialField
import all PowerGap.FineRankBlock
import all PowerGap.FineRankUpgrade
import all PowerGap.FineRawFit
import all PowerGap.FineRayScore
import all PowerGap.FineRemovalBudget
import all PowerGap.FineRootBand
import all PowerGap.FineSampleCost
import all PowerGap.FineScoreCost
import all PowerGap.FineScoreOdds
import all PowerGap.FineScoreRows
import all PowerGap.FineScreenRow
import all PowerGap.FineShieldedRule
import all PowerGap.FineSignedNoise
import all PowerGap.FineSliceConflict
import all PowerGap.FineSliceOrbit
import all PowerGap.FineSliceProjection
import all PowerGap.FineSlotPairs
import all PowerGap.FineSlotQuadruples
import all PowerGap.FineSlotTest
import all PowerGap.FineSmallInitial
import all PowerGap.FineSparseProduct
import all PowerGap.FineSparseProjection
import all PowerGap.FineSpectralMinor
import all PowerGap.FineSphericalCode
import all PowerGap.FineSpreadRise
import all PowerGap.FineSquareCount
import all PowerGap.FineSteadyLedger
import all PowerGap.FineSummandActions
import all PowerGap.FineSummandEstimates
import all PowerGap.FineSymLaw
import all PowerGap.FineSymmetricDegree
import all PowerGap.FineTermFinish
import all PowerGap.FineTermLabels
import all PowerGap.FineTermPrice
import all PowerGap.FineTermPriceAll
import all PowerGap.FineTierRemoval
import all PowerGap.FineTwiceInserts
import all PowerGap.FineTwoAscents
import all PowerGap.FineWalshFreeze
import all PowerGap.FineWalshTags
import all PowerGap.FineWeakScale
import all PowerGap.FineWordTest
import all PowerGap.InitialRescale
import all PowerGap.LastPassAdaptiveWord
import all PowerGap.LastPassArcStep
import all PowerGap.LastPassArcWindow
import all PowerGap.LastPassBalancedAdjoint
import all PowerGap.LastPassBalancedPieces
import all PowerGap.LastPassBiasedWord
import all PowerGap.LastPassCheapScreen
import all PowerGap.LastPassCircleKernel
import all PowerGap.LastPassCoreCluster
import all PowerGap.LastPassDesignAscent
import all PowerGap.LastPassDiagonalNorm
import all PowerGap.LastPassDiscAdvance
import all PowerGap.LastPassDiscOrders
import all PowerGap.LastPassDiscParseval
import all PowerGap.LastPassDiscReturnTail
import all PowerGap.LastPassDiscSlopes
import all PowerGap.LastPassDisjointProduct
import all PowerGap.LastPassEnergySpread
import all PowerGap.LastPassFieldLine
import all PowerGap.LastPassFieldReflection
import all PowerGap.LastPassFieldSquareRecord
import all PowerGap.LastPassFifthRemainder
import all PowerGap.LastPassFittedScale
import all PowerGap.LastPassFlatPair
import all PowerGap.LastPassGramDisplacement
import all PowerGap.LastPassGramTail
import all PowerGap.LastPassGramTarget
import all PowerGap.LastPassGramWeight
import all PowerGap.LastPassIncidentPurity
import all PowerGap.LastPassJoinedWeight
import all PowerGap.LastPassKernelBase
import all PowerGap.LastPassKernelCost
import all PowerGap.LastPassLocalRigidity
import all PowerGap.LastPassMaxPower
import all PowerGap.LastPassMeetingPairs
import all PowerGap.LastPassMixedDiagonal
import all PowerGap.LastPassMixedEntry
import all PowerGap.LastPassOneRemoval
import all PowerGap.LastPassOrbitExclusion
import all PowerGap.LastPassOrderInterpolator
import all PowerGap.LastPassPairBranch
import all PowerGap.LastPassPairSmallCost
import all PowerGap.LastPassPairedErrors
import all PowerGap.LastPassPartOrbit
import all PowerGap.LastPassPhaseCluster
import all PowerGap.LastPassPowerFilter
import all PowerGap.LastPassPrelude
import all PowerGap.LastPassProjectionCapture
import all PowerGap.LastPassRayScore
import all PowerGap.LastPassRealPhase
import all PowerGap.LastPassRecord
import all PowerGap.LastPassRectangularFactors
import all PowerGap.LastPassRegroupSlot
import all PowerGap.LastPassResponse
import all PowerGap.LastPassRootAverage
import all PowerGap.LastPassRotationMean
import all PowerGap.LastPassSampleSelection
import all PowerGap.LastPassScaledOverlap
import all PowerGap.LastPassScaledRoom
import all PowerGap.LastPassScreenTerm
import all PowerGap.LastPassSelect
import all PowerGap.LastPassShellCost
import all PowerGap.LastPassSkewExpect
import all PowerGap.LastPassStableSum
import all PowerGap.LastPassStop
import all PowerGap.LastPassSymmetricDegree
import all PowerGap.LastPassTierFit
import all PowerGap.LastPassTierSchedule
import all PowerGap.LastPassTraceCost
import all PowerGap.LastPassTransposeBlocks
import all PowerGap.LastPassTripleTerms
import all PowerGap.LastPassTurnTolerance
import all PowerGap.LastPassTwoAscents
import all PowerGap.LastPassWeightedDerivative
import all PowerGap.LatestAbelianScale
import all PowerGap.LatestAdaptiveStop
import all PowerGap.LatestAnchoredCover
import all PowerGap.LatestAngleSeparation
import all PowerGap.LatestArcPath
import all PowerGap.LatestArcRep
import all PowerGap.LatestArcWindow
import all PowerGap.LatestArrayWords
import all PowerGap.LatestBridgeRamsey
import all PowerGap.LatestBulkCycle
import all PowerGap.LatestCappedLoss
import all PowerGap.LatestCheapScreen
import all PowerGap.LatestCircleDeficit
import all PowerGap.LatestConjugateMoments
import all PowerGap.LatestCoreTrace
import all PowerGap.LatestCountingBlock
import all PowerGap.LatestCovariance
import all PowerGap.LatestDeepAdaptiveWord
import all PowerGap.LatestDeepArcStep
import all PowerGap.LatestDeepArcWindow
import all PowerGap.LatestDeepBalancedAdjoint
import all PowerGap.LatestDeepBalancedPieces
import all PowerGap.LatestDeepBiasedWord
import all PowerGap.LatestDeepCheapScreen
import all PowerGap.LatestDeepCircleKernel
import all PowerGap.LatestDeepCoreCluster
import all PowerGap.LatestDeepDesignAscent
import all PowerGap.LatestDeepDiagonalNorm
import all PowerGap.LatestDeepDiscAdvance
import all PowerGap.LatestDeepDiscOrders
import all PowerGap.LatestDeepDiscParseval
import all PowerGap.LatestDeepDiscReturnTail
import all PowerGap.LatestDeepDiscSlopes
import all PowerGap.LatestDeepDisjointProduct
import all PowerGap.LatestDeepEnergySpread
import all PowerGap.LatestDeepFieldLine
import all PowerGap.LatestDeepFieldReflection
import all PowerGap.LatestDeepFieldSquareRecord
import all PowerGap.LatestDeepFifthRemainder
import all PowerGap.LatestDeepFittedScale
import all PowerGap.LatestDeepFlatPair
import all PowerGap.LatestDeepGramDisplacement
import all PowerGap.LatestDeepGramTail
import all PowerGap.LatestDeepGramTarget
import all PowerGap.LatestDeepGramWeight
import all PowerGap.LatestDeepIncidentPurity
import all PowerGap.LatestDeepJoinedWeight
import all PowerGap.LatestDeepKernelBase
import all PowerGap.LatestDeepKernelCost
import all PowerGap.LatestDeepLocalRigidity
import all PowerGap.LatestDeepMaxPower
import all PowerGap.LatestDeepMeetingPairs
import all PowerGap.LatestDeepMixedDiagonal
import all PowerGap.LatestDeepMixedEntry
import all PowerGap.LatestDeepOneRemoval
import all PowerGap.LatestDeepOrbitExclusion
import all PowerGap.LatestDeepOrderInterpolator
import all PowerGap.LatestDeepPairBranch
import all PowerGap.LatestDeepPairSmallCost
import all PowerGap.LatestDeepPairedErrors
import all PowerGap.LatestDeepPartOrbit
import all PowerGap.LatestDeepPhaseCluster
import all PowerGap.LatestDeepPowerFilter
import all PowerGap.LatestDeepPrelude
import all PowerGap.LatestDeepProjectionCapture
import all PowerGap.LatestDeepRayScore
import all PowerGap.LatestDeepRealPhase
import all PowerGap.LatestDeepRecord
import all PowerGap.LatestDeepRectangularFactors
import all PowerGap.LatestDeepRegroupSlot
import all PowerGap.LatestDeepResponse
import all PowerGap.LatestDeepRootAverage
import all PowerGap.LatestDeepRotationMean
import all PowerGap.LatestDeepSampleSelection
import all PowerGap.LatestDeepScaledOverlap
import all PowerGap.LatestDeepScaledRoom
import all PowerGap.LatestDeepScreenTerm
import all PowerGap.LatestDeepSelect
import all PowerGap.LatestDeepShellCost
import all PowerGap.LatestDeepSkewExpect
import all PowerGap.LatestDeepStableSum
import all PowerGap.LatestDeepStop
import all PowerGap.LatestDeepSymmetricDegree
import all PowerGap.LatestDeepTierFit
import all PowerGap.LatestDeepTierSchedule
import all PowerGap.LatestDeepTraceCost
import all PowerGap.LatestDeepTransposeBlocks
import all PowerGap.LatestDeepTripleTerms
import all PowerGap.LatestDeepTurnTolerance
import all PowerGap.LatestDeepTwoAscents
import all PowerGap.LatestDeepWeightedDerivative
import all PowerGap.LatestDiagonalSum
import all PowerGap.LatestDiscComplex
import all PowerGap.LatestDiscRegular
import all PowerGap.LatestDiscReturnStart
import all PowerGap.LatestDiscShift
import all PowerGap.LatestFibreScore
import all PowerGap.LatestFieldColumn
import all PowerGap.LatestFifthVariance
import all PowerGap.LatestFirstMoment
import all PowerGap.LatestGaussianFour
import all PowerGap.LatestGramBulk
import all PowerGap.LatestGramCutoff
import all PowerGap.LatestGramMean
import all PowerGap.LatestGramOptionTrace
import all PowerGap.LatestGramTrace
import all PowerGap.LatestGramVacant
import all PowerGap.LatestJetRoom
import all PowerGap.LatestJetSeparation
import all PowerGap.LatestJoinedRule
import all PowerGap.LatestJointCluster
import all PowerGap.LatestKernelFlip
import all PowerGap.LatestKernelUnion
import all PowerGap.LatestLocalChunkCell
import all PowerGap.LatestLocalFitCount
import all PowerGap.LatestLocalLadder
import all PowerGap.LatestLocalProbes
import all PowerGap.LatestLongerAdaptiveWord
import all PowerGap.LatestLongerArcStep
import all PowerGap.LatestLongerArcWindow
import all PowerGap.LatestLongerBalancedAdjoint
import all PowerGap.LatestLongerBalancedPieces
import all PowerGap.LatestLongerBiasedWord
import all PowerGap.LatestLongerCheapScreen
import all PowerGap.LatestLongerCircleKernel
import all PowerGap.LatestLongerCoreCluster
import all PowerGap.LatestLongerDesignAscent
import all PowerGap.LatestLongerDiagonalNorm
import all PowerGap.LatestLongerDiscAdvance
import all PowerGap.LatestLongerDiscOrders
import all PowerGap.LatestLongerDiscParseval
import all PowerGap.LatestLongerDiscReturnTail
import all PowerGap.LatestLongerDiscSlopes
import all PowerGap.LatestLongerDisjointProduct
import all PowerGap.LatestLongerEnergySpread
import all PowerGap.LatestLongerFieldLine
import all PowerGap.LatestLongerFieldReflection
import all PowerGap.LatestLongerFieldSquareRecord
import all PowerGap.LatestLongerFifthRemainder
import all PowerGap.LatestLongerFittedScale
import all PowerGap.LatestLongerFlatPair
import all PowerGap.LatestLongerGramDisplacement
import all PowerGap.LatestLongerGramTail
import all PowerGap.LatestLongerGramTarget
import all PowerGap.LatestLongerGramWeight
import all PowerGap.LatestLongerIncidentPurity
import all PowerGap.LatestLongerJoinedWeight
import all PowerGap.LatestLongerKernelBase
import all PowerGap.LatestLongerKernelCost
import all PowerGap.LatestLongerLocalRigidity
import all PowerGap.LatestLongerMaxPower
import all PowerGap.LatestLongerMeetingPairs
import all PowerGap.LatestLongerMixedDiagonal
import all PowerGap.LatestLongerMixedEntry
import all PowerGap.LatestLongerOneRemoval
import all PowerGap.LatestLongerOrderInterpolator
import all PowerGap.LatestLongerPairBranch
import all PowerGap.LatestLongerPairSmallCost
import all PowerGap.LatestLongerPairedErrors
import all PowerGap.LatestLongerPartOrbit
import all PowerGap.LatestLongerPhaseCluster
import all PowerGap.LatestLongerPowerFilter
import all PowerGap.LatestLongerPrelude
import all PowerGap.LatestLongerProjectionCapture
import all PowerGap.LatestLongerRayScore
import all PowerGap.LatestLongerRealPhase
import all PowerGap.LatestLongerRecord
import all PowerGap.LatestLongerRectangularFactors
import all PowerGap.LatestLongerRegroupSlot
import all PowerGap.LatestLongerResponse
import all PowerGap.LatestLongerRootAverage
import all PowerGap.LatestLongerRotationMean
import all PowerGap.LatestLongerSampleSelection
import all PowerGap.LatestLongerScaledOverlap
import all PowerGap.LatestLongerScaledRoom
import all PowerGap.LatestLongerScreenTerm
import all PowerGap.LatestLongerSelect
import all PowerGap.LatestLongerShellCost
import all PowerGap.LatestLongerSkewExpect
import all PowerGap.LatestLongerStableSum
import all PowerGap.LatestLongerStop
import all PowerGap.LatestLongerSymmetricDegree
import all PowerGap.LatestLongerTierFit
import all PowerGap.LatestLongerTierSchedule
import all PowerGap.LatestLongerTraceCost
import all PowerGap.LatestLongerTransposeBlocks
import all PowerGap.LatestLongerTripleTerms
import all PowerGap.LatestLongerTurnTolerance
import all PowerGap.LatestLongerTwoAscents
import all PowerGap.LatestLongerWeightedDerivative
import all PowerGap.LatestLongerWidth
import all PowerGap.LatestMatTensor
import all PowerGap.LatestNearScalar
import all PowerGap.LatestOpeningWindow
import all PowerGap.LatestOrbitExclusion
import all PowerGap.LatestOrderInterpolator
import all PowerGap.LatestOutputIntegral
import all PowerGap.LatestPaintSum
import all PowerGap.LatestPairMass
import all PowerGap.LatestPartialMotion
import all PowerGap.LatestPartialOverlap
import all PowerGap.LatestPhaseAverage
import all PowerGap.LatestPlaneCommon
import all PowerGap.LatestPowerSieve
import all PowerGap.LatestProjectedSkew
import all PowerGap.LatestProjectionCapture
import all PowerGap.LatestPulseCommutator
import all PowerGap.LatestRadialField
import all PowerGap.LatestRankBlock
import all PowerGap.LatestRankUpgrade
import all PowerGap.LatestRawFit
import all PowerGap.LatestRayScore
import all PowerGap.LatestRemovalBudget
import all PowerGap.LatestRootFactors
import all PowerGap.LatestRowContraction
import all PowerGap.LatestScoreCost
import all PowerGap.LatestScoreOdds
import all PowerGap.LatestScoreRows
import all PowerGap.LatestScreenRow
import all PowerGap.LatestSeparateLists
import all PowerGap.LatestShieldedRule
import all PowerGap.LatestSignedNoise
import all PowerGap.LatestSixthLists
import all PowerGap.LatestSixthRemainder
import all PowerGap.LatestSixthTerms
import all PowerGap.LatestSliceAlign
import all PowerGap.LatestSliceComplex
import all PowerGap.LatestSliceFourth
import all PowerGap.LatestSlotTest
import all PowerGap.LatestSmallInitial
import all PowerGap.LatestSparseProjection
import all PowerGap.LatestSpectralMinor
import all PowerGap.LatestSphericalCode
import all PowerGap.LatestSpreadRise
import all PowerGap.LatestSquareCount
import all PowerGap.LatestSteadyLedger
import all PowerGap.LatestSummandActions
import all PowerGap.LatestSummandPopulation
import all PowerGap.LatestSummandTotal
import all PowerGap.LatestSymLaw
import all PowerGap.LatestSymmetricDegree
import all PowerGap.LatestTermBoth
import all PowerGap.LatestTermClock
import all PowerGap.LatestTermEnd
import all PowerGap.LatestTermPrice
import all PowerGap.LatestThreeSlots
import all PowerGap.LatestTierRemoval
import all PowerGap.LatestTwiceInserts
import all PowerGap.LatestTwoAscents
import all PowerGap.LatestWalshFreeze
import all PowerGap.LatestWalshTags
import all PowerGap.LatestWeakScale
import all PowerGap.LatestWindowPayments
import all PowerGap.LatestWordTest
import all PowerGap.NarrowAbelianScale
import all PowerGap.NarrowAdaptiveSquare
import all PowerGap.NarrowAnchoredCover
import all PowerGap.NarrowAngleSeparation
import all PowerGap.NarrowArcPrecision
import all PowerGap.NarrowArcRep
import all PowerGap.NarrowArrayWords
import all PowerGap.NarrowBulkCycle
import all PowerGap.NarrowCappedLoss
import all PowerGap.NarrowCircleDeficit
import all PowerGap.NarrowConjugateMoments
import all PowerGap.NarrowCoreTrace
import all PowerGap.NarrowCountingBlock
import all PowerGap.NarrowCovariance
import all PowerGap.NarrowDeepAdaptiveWord
import all PowerGap.NarrowDeepArcStep
import all PowerGap.NarrowDeepArcWindow
import all PowerGap.NarrowDeepBalancedAdjoint
import all PowerGap.NarrowDeepBalancedPieces
import all PowerGap.NarrowDeepBiasedWord
import all PowerGap.NarrowDeepCheapScreen
import all PowerGap.NarrowDeepCircleKernel
import all PowerGap.NarrowDeepCoreCluster
import all PowerGap.NarrowDeepDesignAscent
import all PowerGap.NarrowDeepDiagonalNorm
import all PowerGap.NarrowDeepDiscAdvance
import all PowerGap.NarrowDeepDiscOrders
import all PowerGap.NarrowDeepDiscParseval
import all PowerGap.NarrowDeepDiscReturnTail
import all PowerGap.NarrowDeepDiscSlopes
import all PowerGap.NarrowDeepDisjointProduct
import all PowerGap.NarrowDeepEnergySpread
import all PowerGap.NarrowDeepFieldLine
import all PowerGap.NarrowDeepFieldReflection
import all PowerGap.NarrowDeepFieldSquareRecord
import all PowerGap.NarrowDeepFifthRemainder
import all PowerGap.NarrowDeepFittedScale
import all PowerGap.NarrowDeepFlatPair
import all PowerGap.NarrowDeepGramDisplacement
import all PowerGap.NarrowDeepGramTail
import all PowerGap.NarrowDeepGramTarget
import all PowerGap.NarrowDeepGramWeight
import all PowerGap.NarrowDeepIncidentPurity
import all PowerGap.NarrowDeepJoinedWeight
import all PowerGap.NarrowDeepKernelBase
import all PowerGap.NarrowDeepKernelCost
import all PowerGap.NarrowDeepLocalRigidity
import all PowerGap.NarrowDeepMaxPower
import all PowerGap.NarrowDeepMeetingPairs
import all PowerGap.NarrowDeepMixedDiagonal
import all PowerGap.NarrowDeepMixedEntry
import all PowerGap.NarrowDeepOneRemoval
import all PowerGap.NarrowDeepOrbitExclusion
import all PowerGap.NarrowDeepOrderInterpolator
import all PowerGap.NarrowDeepPairBranch
import all PowerGap.NarrowDeepPairSmallCost
import all PowerGap.NarrowDeepPairedErrors
import all PowerGap.NarrowDeepPartOrbit
import all PowerGap.NarrowDeepPhaseCluster
import all PowerGap.NarrowDeepPowerFilter
import all PowerGap.NarrowDeepPrelude
import all PowerGap.NarrowDeepProjectionCapture
import all PowerGap.NarrowDeepRayScore
import all PowerGap.NarrowDeepRealPhase
import all PowerGap.NarrowDeepRecord
import all PowerGap.NarrowDeepRectangularFactors
import all PowerGap.NarrowDeepRegroupSlot
import all PowerGap.NarrowDeepResponse
import all PowerGap.NarrowDeepRootAverage
import all PowerGap.NarrowDeepRotationMean
import all PowerGap.NarrowDeepSampleSelection
import all PowerGap.NarrowDeepScaledOverlap
import all PowerGap.NarrowDeepScaledRoom
import all PowerGap.NarrowDeepScreenTerm
import all PowerGap.NarrowDeepSelect
import all PowerGap.NarrowDeepShellCost
import all PowerGap.NarrowDeepSkewExpect
import all PowerGap.NarrowDeepStableSum
import all PowerGap.NarrowDeepStop
import all PowerGap.NarrowDeepSymmetricDegree
import all PowerGap.NarrowDeepTierFit
import all PowerGap.NarrowDeepTierSchedule
import all PowerGap.NarrowDeepTraceCost
import all PowerGap.NarrowDeepTransposeBlocks
import all PowerGap.NarrowDeepTripleTerms
import all PowerGap.NarrowDeepTurnTolerance
import all PowerGap.NarrowDeepTwoAscents
import all PowerGap.NarrowDeepWeightedDerivative
import all PowerGap.NarrowDiagonalSum
import all PowerGap.NarrowDiscComplex
import all PowerGap.NarrowDiscRegular
import all PowerGap.NarrowDiscReturnStart
import all PowerGap.NarrowDiscShift
import all PowerGap.NarrowFibreScore
import all PowerGap.NarrowFieldColumn
import all PowerGap.NarrowFifthVariance
import all PowerGap.NarrowFirstMoment
import all PowerGap.NarrowGaussianFour
import all PowerGap.NarrowGramBulk
import all PowerGap.NarrowGramCutoff
import all PowerGap.NarrowGramMean
import all PowerGap.NarrowGramOptionTrace
import all PowerGap.NarrowGramTrace
import all PowerGap.NarrowGramVacant
import all PowerGap.NarrowJetRoom
import all PowerGap.NarrowJetSeparation
import all PowerGap.NarrowJoinedRule
import all PowerGap.NarrowJointCluster
import all PowerGap.NarrowKernelFlip
import all PowerGap.NarrowKernelUnion
import all PowerGap.NarrowLastPassAdaptiveWord
import all PowerGap.NarrowLastPassArcStep
import all PowerGap.NarrowLastPassArcWindow
import all PowerGap.NarrowLastPassBalancedAdjoint
import all PowerGap.NarrowLastPassBalancedPieces
import all PowerGap.NarrowLastPassBiasedWord
import all PowerGap.NarrowLastPassCheapScreen
import all PowerGap.NarrowLastPassCircleKernel
import all PowerGap.NarrowLastPassCoreCluster
import all PowerGap.NarrowLastPassDesignAscent
import all PowerGap.NarrowLastPassDiagonalNorm
import all PowerGap.NarrowLastPassDiscAdvance
import all PowerGap.NarrowLastPassDiscOrders
import all PowerGap.NarrowLastPassDiscParseval
import all PowerGap.NarrowLastPassDiscReturnTail
import all PowerGap.NarrowLastPassDiscSlopes
import all PowerGap.NarrowLastPassDisjointProduct
import all PowerGap.NarrowLastPassEnergySpread
import all PowerGap.NarrowLastPassFieldLine
import all PowerGap.NarrowLastPassFieldReflection
import all PowerGap.NarrowLastPassFieldSquareRecord
import all PowerGap.NarrowLastPassFifthRemainder
import all PowerGap.NarrowLastPassFittedScale
import all PowerGap.NarrowLastPassFlatPair
import all PowerGap.NarrowLastPassGramDisplacement
import all PowerGap.NarrowLastPassGramTail
import all PowerGap.NarrowLastPassGramTarget
import all PowerGap.NarrowLastPassGramWeight
import all PowerGap.NarrowLastPassIncidentPurity
import all PowerGap.NarrowLastPassJoinedWeight
import all PowerGap.NarrowLastPassKernelBase
import all PowerGap.NarrowLastPassKernelCost
import all PowerGap.NarrowLastPassLocalRigidity
import all PowerGap.NarrowLastPassMaxPower
import all PowerGap.NarrowLastPassMeetingPairs
import all PowerGap.NarrowLastPassMixedDiagonal
import all PowerGap.NarrowLastPassMixedEntry
import all PowerGap.NarrowLastPassOneRemoval
import all PowerGap.NarrowLastPassOrbitExclusion
import all PowerGap.NarrowLastPassOrderInterpolator
import all PowerGap.NarrowLastPassPairBranch
import all PowerGap.NarrowLastPassPairSmallCost
import all PowerGap.NarrowLastPassPairedErrors
import all PowerGap.NarrowLastPassPartOrbit
import all PowerGap.NarrowLastPassPhaseCluster
import all PowerGap.NarrowLastPassPowerFilter
import all PowerGap.NarrowLastPassPrelude
import all PowerGap.NarrowLastPassProjectionCapture
import all PowerGap.NarrowLastPassRayScore
import all PowerGap.NarrowLastPassRealPhase
import all PowerGap.NarrowLastPassRecord
import all PowerGap.NarrowLastPassRectangularFactors
import all PowerGap.NarrowLastPassRegroupSlot
import all PowerGap.NarrowLastPassResponse
import all PowerGap.NarrowLastPassRootAverage
import all PowerGap.NarrowLastPassRotationMean
import all PowerGap.NarrowLastPassSampleSelection
import all PowerGap.NarrowLastPassScaledOverlap
import all PowerGap.NarrowLastPassScaledRoom
import all PowerGap.NarrowLastPassScreenTerm
import all PowerGap.NarrowLastPassSelect
import all PowerGap.NarrowLastPassShellCost
import all PowerGap.NarrowLastPassSkewExpect
import all PowerGap.NarrowLastPassStableSum
import all PowerGap.NarrowLastPassStop
import all PowerGap.NarrowLastPassSymmetricDegree
import all PowerGap.NarrowLastPassTierFit
import all PowerGap.NarrowLastPassTierSchedule
import all PowerGap.NarrowLastPassTraceCost
import all PowerGap.NarrowLastPassTransposeBlocks
import all PowerGap.NarrowLastPassTripleTerms
import all PowerGap.NarrowLastPassTurnTolerance
import all PowerGap.NarrowLastPassTwoAscents
import all PowerGap.NarrowLastPassWeightedDerivative
import all PowerGap.NarrowLocalChunkCell
import all PowerGap.NarrowLocalFitCount
import all PowerGap.NarrowLocalLadder
import all PowerGap.NarrowLocalProbes
import all PowerGap.NarrowLongerAdaptiveWord
import all PowerGap.NarrowLongerArcStep
import all PowerGap.NarrowLongerArcWindow
import all PowerGap.NarrowLongerBalancedAdjoint
import all PowerGap.NarrowLongerBalancedPieces
import all PowerGap.NarrowLongerBiasedWord
import all PowerGap.NarrowLongerCheapScreen
import all PowerGap.NarrowLongerCircleKernel
import all PowerGap.NarrowLongerCoreCluster
import all PowerGap.NarrowLongerDesignAscent
import all PowerGap.NarrowLongerDiagonalNorm
import all PowerGap.NarrowLongerDiscAdvance
import all PowerGap.NarrowLongerDiscOrders
import all PowerGap.NarrowLongerDiscParseval
import all PowerGap.NarrowLongerDiscReturnTail
import all PowerGap.NarrowLongerDiscSlopes
import all PowerGap.NarrowLongerDisjointProduct
import all PowerGap.NarrowLongerEnergySpread
import all PowerGap.NarrowLongerFieldLine
import all PowerGap.NarrowLongerFieldReflection
import all PowerGap.NarrowLongerFieldSquareRecord
import all PowerGap.NarrowLongerFifthRemainder
import all PowerGap.NarrowLongerFittedScale
import all PowerGap.NarrowLongerFlatPair
import all PowerGap.NarrowLongerGramDisplacement
import all PowerGap.NarrowLongerGramTail
import all PowerGap.NarrowLongerGramTarget
import all PowerGap.NarrowLongerGramWeight
import all PowerGap.NarrowLongerIncidentPurity
import all PowerGap.NarrowLongerJoinedWeight
import all PowerGap.NarrowLongerKernelBase
import all PowerGap.NarrowLongerKernelCost
import all PowerGap.NarrowLongerLocalRigidity
import all PowerGap.NarrowLongerMaxPower
import all PowerGap.NarrowLongerMeetingPairs
import all PowerGap.NarrowLongerMixedDiagonal
import all PowerGap.NarrowLongerMixedEntry
import all PowerGap.NarrowLongerOneRemoval
import all PowerGap.NarrowLongerOrderInterpolator
import all PowerGap.NarrowLongerPairBranch
import all PowerGap.NarrowLongerPairSmallCost
import all PowerGap.NarrowLongerPairedErrors
import all PowerGap.NarrowLongerPartOrbit
import all PowerGap.NarrowLongerPhaseCluster
import all PowerGap.NarrowLongerPowerFilter
import all PowerGap.NarrowLongerPrelude
import all PowerGap.NarrowLongerProjectionCapture
import all PowerGap.NarrowLongerRayScore
import all PowerGap.NarrowLongerRealPhase
import all PowerGap.NarrowLongerRecord
import all PowerGap.NarrowLongerRectangularFactors
import all PowerGap.NarrowLongerRegroupSlot
import all PowerGap.NarrowLongerResponse
import all PowerGap.NarrowLongerRootAverage
import all PowerGap.NarrowLongerRotationMean
import all PowerGap.NarrowLongerSampleSelection
import all PowerGap.NarrowLongerScaledOverlap
import all PowerGap.NarrowLongerScaledRoom
import all PowerGap.NarrowLongerScreenTerm
import all PowerGap.NarrowLongerSelect
import all PowerGap.NarrowLongerShellCost
import all PowerGap.NarrowLongerSkewExpect
import all PowerGap.NarrowLongerStableSum
import all PowerGap.NarrowLongerStop
import all PowerGap.NarrowLongerSymmetricDegree
import all PowerGap.NarrowLongerTierFit
import all PowerGap.NarrowLongerTierSchedule
import all PowerGap.NarrowLongerTraceCost
import all PowerGap.NarrowLongerTransposeBlocks
import all PowerGap.NarrowLongerTripleTerms
import all PowerGap.NarrowLongerTurnTolerance
import all PowerGap.NarrowLongerTwoAscents
import all PowerGap.NarrowLongerWeightedDerivative
import all PowerGap.NarrowLongerWidth
import all PowerGap.NarrowMatTensor
import all PowerGap.NarrowMeshReopen
import all PowerGap.NarrowNearScalar
import all PowerGap.NarrowOpeningFamily
import all PowerGap.NarrowOrbitExclusion
import all PowerGap.NarrowOrderInterpolator
import all PowerGap.NarrowOutputIntegral
import all PowerGap.NarrowPaintSum
import all PowerGap.NarrowPairMass
import all PowerGap.NarrowPartialMotion
import all PowerGap.NarrowPartialOverlap
import all PowerGap.NarrowPhaseAverage
import all PowerGap.NarrowPlaneCommon
import all PowerGap.NarrowPowerClipped
import all PowerGap.NarrowPowerCorrelation
import all PowerGap.NarrowPowerSieve
import all PowerGap.NarrowProjectedSkew
import all PowerGap.NarrowProjectionCapture
import all PowerGap.NarrowPulseCommutator
import all PowerGap.NarrowRadialField
import all PowerGap.NarrowRankBlock
import all PowerGap.NarrowRankUpgrade
import all PowerGap.NarrowRawFit
import all PowerGap.NarrowRayPath
import all PowerGap.NarrowRayScore
import all PowerGap.NarrowRemovalBudget
import all PowerGap.NarrowRowContraction
import all PowerGap.NarrowScoreCost
import all PowerGap.NarrowScoreOdds
import all PowerGap.NarrowScoreRows
import all PowerGap.NarrowScreenExistence
import all PowerGap.NarrowScreenRow
import all PowerGap.NarrowSeparateLists
import all PowerGap.NarrowShieldedRule
import all PowerGap.NarrowSignedNoise
import all PowerGap.NarrowSixthLists
import all PowerGap.NarrowSixthRemainder
import all PowerGap.NarrowSixthTerms
import all PowerGap.NarrowSliceBounds
import all PowerGap.NarrowSlicePulse
import all PowerGap.NarrowSliceWord
import all PowerGap.NarrowSlotTest
import all PowerGap.NarrowSmallInitial
import all PowerGap.NarrowSparseProjection
import all PowerGap.NarrowSpectralMinor
import all PowerGap.NarrowSphericalCode
import all PowerGap.NarrowSpreadRise
import all PowerGap.NarrowSquareCount
import all PowerGap.NarrowSteadyLedger
import all PowerGap.NarrowSummandActions
import all PowerGap.NarrowSummandCore
import all PowerGap.NarrowSummandWindow
import all PowerGap.NarrowSymLaw
import all PowerGap.NarrowSymmetricDegree
import all PowerGap.NarrowTermCentral
import all PowerGap.NarrowTermFill
import all PowerGap.NarrowTermPrice
import all PowerGap.NarrowTermReject
import all PowerGap.NarrowThreeSlots
import all PowerGap.NarrowTierRemoval
import all PowerGap.NarrowTwiceInserts
import all PowerGap.NarrowTwoAscents
import all PowerGap.NarrowWalshFreeze
import all PowerGap.NarrowWalshTags
import all PowerGap.NarrowWeakScale
import all PowerGap.NarrowWordTest
import all PowerGap.NearDeepAdaptiveWord
import all PowerGap.NearDeepArcStep
import all PowerGap.NearDeepArcWindow
import all PowerGap.NearDeepBalancedAdjoint
import all PowerGap.NearDeepBalancedPieces
import all PowerGap.NearDeepBiasedWord
import all PowerGap.NearDeepCheapScreen
import all PowerGap.NearDeepCircleKernel
import all PowerGap.NearDeepCoreCluster
import all PowerGap.NearDeepDesignAscent
import all PowerGap.NearDeepDiagonalNorm
import all PowerGap.NearDeepDiscAdvance
import all PowerGap.NearDeepDiscOrders
import all PowerGap.NearDeepDiscParseval
import all PowerGap.NearDeepDiscReturnTail
import all PowerGap.NearDeepDiscSlopes
import all PowerGap.NearDeepDisjointProduct
import all PowerGap.NearDeepEnergySpread
import all PowerGap.NearDeepFieldLine
import all PowerGap.NearDeepFieldReflection
import all PowerGap.NearDeepFieldSquareRecord
import all PowerGap.NearDeepFifthRemainder
import all PowerGap.NearDeepFittedScale
import all PowerGap.NearDeepFlatPair
import all PowerGap.NearDeepGramDisplacement
import all PowerGap.NearDeepGramTail
import all PowerGap.NearDeepGramTarget
import all PowerGap.NearDeepGramWeight
import all PowerGap.NearDeepIncidentPurity
import all PowerGap.NearDeepJoinedWeight
import all PowerGap.NearDeepKernelBase
import all PowerGap.NearDeepKernelCost
import all PowerGap.NearDeepLocalRigidity
import all PowerGap.NearDeepMaxPower
import all PowerGap.NearDeepMeetingPairs
import all PowerGap.NearDeepMixedDiagonal
import all PowerGap.NearDeepMixedEntry
import all PowerGap.NearDeepOneRemoval
import all PowerGap.NearDeepOrbitExclusion
import all PowerGap.NearDeepOrderInterpolator
import all PowerGap.NearDeepPairBranch
import all PowerGap.NearDeepPairSmallCost
import all PowerGap.NearDeepPairedErrors
import all PowerGap.NearDeepPartOrbit
import all PowerGap.NearDeepPhaseCluster
import all PowerGap.NearDeepPowerFilter
import all PowerGap.NearDeepPrelude
import all PowerGap.NearDeepProjectionCapture
import all PowerGap.NearDeepRayScore
import all PowerGap.NearDeepRealPhase
import all PowerGap.NearDeepRecord
import all PowerGap.NearDeepRectangularFactors
import all PowerGap.NearDeepRegroupSlot
import all PowerGap.NearDeepResponse
import all PowerGap.NearDeepRootAverage
import all PowerGap.NearDeepRotationMean
import all PowerGap.NearDeepSampleSelection
import all PowerGap.NearDeepScaledOverlap
import all PowerGap.NearDeepScaledRoom
import all PowerGap.NearDeepScreenTerm
import all PowerGap.NearDeepSelect
import all PowerGap.NearDeepShellCost
import all PowerGap.NearDeepSkewExpect
import all PowerGap.NearDeepStableSum
import all PowerGap.NearDeepStop
import all PowerGap.NearDeepSymmetricDegree
import all PowerGap.NearDeepTierFit
import all PowerGap.NearDeepTierSchedule
import all PowerGap.NearDeepTraceCost
import all PowerGap.NearDeepTransposeBlocks
import all PowerGap.NearDeepTripleTerms
import all PowerGap.NearDeepTurnTolerance
import all PowerGap.NearDeepTwoAscents
import all PowerGap.NearDeepWeightedDerivative
import all PowerGap.NearLastAdaptiveWord
import all PowerGap.NearLastArcStep
import all PowerGap.NearLastArcWindow
import all PowerGap.NearLastBalancedAdjoint
import all PowerGap.NearLastBalancedPieces
import all PowerGap.NearLastBiasedWord
import all PowerGap.NearLastCheapScreen
import all PowerGap.NearLastCircleKernel
import all PowerGap.NearLastCoreCluster
import all PowerGap.NearLastDesignAscent
import all PowerGap.NearLastDiagonalNorm
import all PowerGap.NearLastDiscAdvance
import all PowerGap.NearLastDiscOrders
import all PowerGap.NearLastDiscParseval
import all PowerGap.NearLastDiscReturnTail
import all PowerGap.NearLastDiscSlopes
import all PowerGap.NearLastDisjointProduct
import all PowerGap.NearLastEnergySpread
import all PowerGap.NearLastFieldLine
import all PowerGap.NearLastFieldReflection
import all PowerGap.NearLastFieldSquareRecord
import all PowerGap.NearLastFifthRemainder
import all PowerGap.NearLastFittedScale
import all PowerGap.NearLastFlatPair
import all PowerGap.NearLastGramDisplacement
import all PowerGap.NearLastGramTail
import all PowerGap.NearLastGramTarget
import all PowerGap.NearLastGramWeight
import all PowerGap.NearLastIncidentPurity
import all PowerGap.NearLastJoinedWeight
import all PowerGap.NearLastKernelBase
import all PowerGap.NearLastKernelCost
import all PowerGap.NearLastLocalRigidity
import all PowerGap.NearLastMaxPower
import all PowerGap.NearLastMeetingPairs
import all PowerGap.NearLastMixedDiagonal
import all PowerGap.NearLastMixedEntry
import all PowerGap.NearLastOneRemoval
import all PowerGap.NearLastOrbitExclusion
import all PowerGap.NearLastOrderInterpolator
import all PowerGap.NearLastPairBranch
import all PowerGap.NearLastPairSmallCost
import all PowerGap.NearLastPairedErrors
import all PowerGap.NearLastPartOrbit
import all PowerGap.NearLastPhaseCluster
import all PowerGap.NearLastPowerFilter
import all PowerGap.NearLastPrelude
import all PowerGap.NearLastProjectionCapture
import all PowerGap.NearLastRayScore
import all PowerGap.NearLastRealPhase
import all PowerGap.NearLastRecord
import all PowerGap.NearLastRectangularFactors
import all PowerGap.NearLastRegroupSlot
import all PowerGap.NearLastResponse
import all PowerGap.NearLastRootAverage
import all PowerGap.NearLastRotationMean
import all PowerGap.NearLastSampleSelection
import all PowerGap.NearLastScaledOverlap
import all PowerGap.NearLastScaledRoom
import all PowerGap.NearLastScreenTerm
import all PowerGap.NearLastSelect
import all PowerGap.NearLastShellCost
import all PowerGap.NearLastSkewExpect
import all PowerGap.NearLastStableSum
import all PowerGap.NearLastStop
import all PowerGap.NearLastSymmetricDegree
import all PowerGap.NearLastTierFit
import all PowerGap.NearLastTierSchedule
import all PowerGap.NearLastTraceCost
import all PowerGap.NearLastTransposeBlocks
import all PowerGap.NearLastTripleTerms
import all PowerGap.NearLastTurnTolerance
import all PowerGap.NearLastTwoAscents
import all PowerGap.NearLastWeightedDerivative
import all PowerGap.NearLongAdaptiveWord
import all PowerGap.NearLongArcStep
import all PowerGap.NearLongArcWindow
import all PowerGap.NearLongBalancedAdjoint
import all PowerGap.NearLongBalancedPieces
import all PowerGap.NearLongBiasedWord
import all PowerGap.NearLongCheapScreen
import all PowerGap.NearLongChoice
import all PowerGap.NearLongCircleKernel
import all PowerGap.NearLongCoreCluster
import all PowerGap.NearLongDesignAscent
import all PowerGap.NearLongDiagonalNorm
import all PowerGap.NearLongDiscAdvance
import all PowerGap.NearLongDiscOrders
import all PowerGap.NearLongDiscParseval
import all PowerGap.NearLongDiscReturnTail
import all PowerGap.NearLongDiscSlopes
import all PowerGap.NearLongDisjointProduct
import all PowerGap.NearLongEnergySpread
import all PowerGap.NearLongFieldLine
import all PowerGap.NearLongFieldReflection
import all PowerGap.NearLongFieldSquareRecord
import all PowerGap.NearLongFifthRemainder
import all PowerGap.NearLongFittedScale
import all PowerGap.NearLongFlatPair
import all PowerGap.NearLongGramDisplacement
import all PowerGap.NearLongGramTail
import all PowerGap.NearLongGramTarget
import all PowerGap.NearLongGramWeight
import all PowerGap.NearLongIncidentPurity
import all PowerGap.NearLongJoinedWeight
import all PowerGap.NearLongKernelBase
import all PowerGap.NearLongKernelCost
import all PowerGap.NearLongLocalRigidity
import all PowerGap.NearLongMaxPower
import all PowerGap.NearLongMeetingPairs
import all PowerGap.NearLongMixedDiagonal
import all PowerGap.NearLongMixedEntry
import all PowerGap.NearLongOneRemoval
import all PowerGap.NearLongOrbitExclusion
import all PowerGap.NearLongOrderInterpolator
import all PowerGap.NearLongPairBranch
import all PowerGap.NearLongPairSmallCost
import all PowerGap.NearLongPairedErrors
import all PowerGap.NearLongPartOrbit
import all PowerGap.NearLongPhaseCluster
import all PowerGap.NearLongPowerFilter
import all PowerGap.NearLongPrelude
import all PowerGap.NearLongProjectionCapture
import all PowerGap.NearLongRayScore
import all PowerGap.NearLongRealPhase
import all PowerGap.NearLongRecord
import all PowerGap.NearLongRectangularFactors
import all PowerGap.NearLongRegroupSlot
import all PowerGap.NearLongResponse
import all PowerGap.NearLongRootAverage
import all PowerGap.NearLongRotationMean
import all PowerGap.NearLongSampleSelection
import all PowerGap.NearLongScaledOverlap
import all PowerGap.NearLongScaledRoom
import all PowerGap.NearLongScreenTerm
import all PowerGap.NearLongSelect
import all PowerGap.NearLongShellCost
import all PowerGap.NearLongSkewExpect
import all PowerGap.NearLongStableSum
import all PowerGap.NearLongStop
import all PowerGap.NearLongSymmetricDegree
import all PowerGap.NearLongTierFit
import all PowerGap.NearLongTierSchedule
import all PowerGap.NearLongTraceCost
import all PowerGap.NearLongTransposeBlocks
import all PowerGap.NearLongTripleTerms
import all PowerGap.NearLongTurnTolerance
import all PowerGap.NearLongTwoAscents
import all PowerGap.NearLongWeightedDerivative
import all PowerGap.NearLongWidth
import all PowerGap.NearNextAdaptiveWord
import all PowerGap.NearNextArcStep
import all PowerGap.NearNextArcWindow
import all PowerGap.NearNextBalancedAdjoint
import all PowerGap.NearNextBalancedPieces
import all PowerGap.NearNextBiasedWord
import all PowerGap.NearNextCheapScreen
import all PowerGap.NearNextCircleKernel
import all PowerGap.NearNextCoreCluster
import all PowerGap.NearNextDesignAscent
import all PowerGap.NearNextDiagonalNorm
import all PowerGap.NearNextDiscAdvance
import all PowerGap.NearNextDiscOrders
import all PowerGap.NearNextDiscParseval
import all PowerGap.NearNextDiscReturnTail
import all PowerGap.NearNextDiscSlopes
import all PowerGap.NearNextDisjointProduct
import all PowerGap.NearNextEnergySpread
import all PowerGap.NearNextFieldLine
import all PowerGap.NearNextFieldReflection
import all PowerGap.NearNextFieldSquareRecord
import all PowerGap.NearNextFifthRemainder
import all PowerGap.NearNextFittedScale
import all PowerGap.NearNextFlatPair
import all PowerGap.NearNextGramDisplacement
import all PowerGap.NearNextGramTail
import all PowerGap.NearNextGramTarget
import all PowerGap.NearNextGramWeight
import all PowerGap.NearNextIncidentPurity
import all PowerGap.NearNextJoinedWeight
import all PowerGap.NearNextKernelBase
import all PowerGap.NearNextKernelCost
import all PowerGap.NearNextLocalRigidity
import all PowerGap.NearNextMaxPower
import all PowerGap.NearNextMeetingPairs
import all PowerGap.NearNextMixedDiagonal
import all PowerGap.NearNextMixedEntry
import all PowerGap.NearNextOneRemoval
import all PowerGap.NearNextOrbitExclusion
import all PowerGap.NearNextOrderInterpolator
import all PowerGap.NearNextPairBranch
import all PowerGap.NearNextPairSmallCost
import all PowerGap.NearNextPairedErrors
import all PowerGap.NearNextPartOrbit
import all PowerGap.NearNextPhaseCluster
import all PowerGap.NearNextPowerFilter
import all PowerGap.NearNextPrelude
import all PowerGap.NearNextProjectionCapture
import all PowerGap.NearNextRayScore
import all PowerGap.NearNextRealPhase
import all PowerGap.NearNextRecord
import all PowerGap.NearNextRectangularFactors
import all PowerGap.NearNextRegroupSlot
import all PowerGap.NearNextResponse
import all PowerGap.NearNextRootAverage
import all PowerGap.NearNextRotationMean
import all PowerGap.NearNextSampleSelection
import all PowerGap.NearNextScaledOverlap
import all PowerGap.NearNextScaledRoom
import all PowerGap.NearNextScreenTerm
import all PowerGap.NearNextSelect
import all PowerGap.NearNextShellCost
import all PowerGap.NearNextSkewExpect
import all PowerGap.NearNextStableSum
import all PowerGap.NearNextStop
import all PowerGap.NearNextSymmetricDegree
import all PowerGap.NearNextTierFit
import all PowerGap.NearNextTierSchedule
import all PowerGap.NearNextTraceCost
import all PowerGap.NearNextTransposeBlocks
import all PowerGap.NearNextTripleTerms
import all PowerGap.NearNextTurnTolerance
import all PowerGap.NearNextTwoAscents
import all PowerGap.NearNextWeightedDerivative
import all PowerGap.NextPassAdaptiveWord
import all PowerGap.NextPassArcStep
import all PowerGap.NextPassArcWindow
import all PowerGap.NextPassBalancedAdjoint
import all PowerGap.NextPassBalancedPieces
import all PowerGap.NextPassBiasedWord
import all PowerGap.NextPassCheapScreen
import all PowerGap.NextPassCircleKernel
import all PowerGap.NextPassCoreCluster
import all PowerGap.NextPassDesignAscent
import all PowerGap.NextPassDiagonalNorm
import all PowerGap.NextPassDiscAdvance
import all PowerGap.NextPassDiscOrders
import all PowerGap.NextPassDiscParseval
import all PowerGap.NextPassDiscReturnTail
import all PowerGap.NextPassDiscSlopes
import all PowerGap.NextPassDisjointProduct
import all PowerGap.NextPassEnergySpread
import all PowerGap.NextPassFieldLine
import all PowerGap.NextPassFieldReflection
import all PowerGap.NextPassFieldSquareRecord
import all PowerGap.NextPassFifthRemainder
import all PowerGap.NextPassFittedScale
import all PowerGap.NextPassFlatPair
import all PowerGap.NextPassGramDisplacement
import all PowerGap.NextPassGramTail
import all PowerGap.NextPassGramTarget
import all PowerGap.NextPassGramWeight
import all PowerGap.NextPassIncidentPurity
import all PowerGap.NextPassJoinedWeight
import all PowerGap.NextPassKernelBase
import all PowerGap.NextPassKernelCost
import all PowerGap.NextPassLocalRigidity
import all PowerGap.NextPassMaxPower
import all PowerGap.NextPassMeetingPairs
import all PowerGap.NextPassMixedDiagonal
import all PowerGap.NextPassMixedEntry
import all PowerGap.NextPassOneRemoval
import all PowerGap.NextPassOrbitExclusion
import all PowerGap.NextPassOrderInterpolator
import all PowerGap.NextPassPairBranch
import all PowerGap.NextPassPairSmallCost
import all PowerGap.NextPassPairedErrors
import all PowerGap.NextPassPartOrbit
import all PowerGap.NextPassPhaseCluster
import all PowerGap.NextPassPowerFilter
import all PowerGap.NextPassPrelude
import all PowerGap.NextPassProjectionCapture
import all PowerGap.NextPassRayScore
import all PowerGap.NextPassRealPhase
import all PowerGap.NextPassRecord
import all PowerGap.NextPassRectangularFactors
import all PowerGap.NextPassRegroupSlot
import all PowerGap.NextPassResponse
import all PowerGap.NextPassRootAverage
import all PowerGap.NextPassRotationMean
import all PowerGap.NextPassSampleSelection
import all PowerGap.NextPassScaledOverlap
import all PowerGap.NextPassScaledRoom
import all PowerGap.NextPassScreenTerm
import all PowerGap.NextPassSelect
import all PowerGap.NextPassShellCost
import all PowerGap.NextPassSkewExpect
import all PowerGap.NextPassStableSum
import all PowerGap.NextPassStop
import all PowerGap.NextPassSymmetricDegree
import all PowerGap.NextPassTierFit
import all PowerGap.NextPassTierSchedule
import all PowerGap.NextPassTraceCost
import all PowerGap.NextPassTransposeBlocks
import all PowerGap.NextPassTripleTerms
import all PowerGap.NextPassTurnTolerance
import all PowerGap.NextPassTwoAscents
import all PowerGap.NextPassWeightedDerivative
import all PowerGap.PaceAdaptiveSquare
import all PowerGap.PaceArcPrecision
import all PowerGap.PaceDeepAdaptiveWord
import all PowerGap.PaceDeepArcStep
import all PowerGap.PaceDeepArcWindow
import all PowerGap.PaceDeepBalancedAdjoint
import all PowerGap.PaceDeepBalancedPieces
import all PowerGap.PaceDeepBiasedWord
import all PowerGap.PaceDeepCheapScreen
import all PowerGap.PaceDeepCircleKernel
import all PowerGap.PaceDeepCoreCluster
import all PowerGap.PaceDeepDesignAscent
import all PowerGap.PaceDeepDiagonalNorm
import all PowerGap.PaceDeepDiscAdvance
import all PowerGap.PaceDeepDiscOrders
import all PowerGap.PaceDeepDiscParseval
import all PowerGap.PaceDeepDiscReturnTail
import all PowerGap.PaceDeepDiscSlopes
import all PowerGap.PaceDeepDisjointProduct
import all PowerGap.PaceDeepEnergySpread
import all PowerGap.PaceDeepFieldLine
import all PowerGap.PaceDeepFieldReflection
import all PowerGap.PaceDeepFieldSquareRecord
import all PowerGap.PaceDeepFifthRemainder
import all PowerGap.PaceDeepFittedScale
import all PowerGap.PaceDeepFlatPair
import all PowerGap.PaceDeepGramDisplacement
import all PowerGap.PaceDeepGramTail
import all PowerGap.PaceDeepGramTarget
import all PowerGap.PaceDeepGramWeight
import all PowerGap.PaceDeepIncidentPurity
import all PowerGap.PaceDeepJoinedWeight
import all PowerGap.PaceDeepKernelBase
import all PowerGap.PaceDeepKernelCost
import all PowerGap.PaceDeepLocalRigidity
import all PowerGap.PaceDeepMaxPower
import all PowerGap.PaceDeepMeetingPairs
import all PowerGap.PaceDeepMixedDiagonal
import all PowerGap.PaceDeepMixedEntry
import all PowerGap.PaceDeepOneRemoval
import all PowerGap.PaceDeepOrbitExclusion
import all PowerGap.PaceDeepOrderInterpolator
import all PowerGap.PaceDeepPairBranch
import all PowerGap.PaceDeepPairSmallCost
import all PowerGap.PaceDeepPairedErrors
import all PowerGap.PaceDeepPartOrbit
import all PowerGap.PaceDeepPhaseCluster
import all PowerGap.PaceDeepPowerFilter
import all PowerGap.PaceDeepPrelude
import all PowerGap.PaceDeepProjectionCapture
import all PowerGap.PaceDeepRayScore
import all PowerGap.PaceDeepRealPhase
import all PowerGap.PaceDeepRecord
import all PowerGap.PaceDeepRectangularFactors
import all PowerGap.PaceDeepRegroupSlot
import all PowerGap.PaceDeepResponse
import all PowerGap.PaceDeepRootAverage
import all PowerGap.PaceDeepRotationMean
import all PowerGap.PaceDeepSampleSelection
import all PowerGap.PaceDeepScaledOverlap
import all PowerGap.PaceDeepScaledRoom
import all PowerGap.PaceDeepScreenTerm
import all PowerGap.PaceDeepSelect
import all PowerGap.PaceDeepShellCost
import all PowerGap.PaceDeepSkewExpect
import all PowerGap.PaceDeepStableSum
import all PowerGap.PaceDeepStop
import all PowerGap.PaceDeepSymmetricDegree
import all PowerGap.PaceDeepTierFit
import all PowerGap.PaceDeepTierSchedule
import all PowerGap.PaceDeepTraceCost
import all PowerGap.PaceDeepTransposeBlocks
import all PowerGap.PaceDeepTripleTerms
import all PowerGap.PaceDeepTurnTolerance
import all PowerGap.PaceDeepTwoAscents
import all PowerGap.PaceDeepWeightedDerivative
import all PowerGap.PaceFifthVariance
import all PowerGap.PaceGramMean
import all PowerGap.PaceLastPassAdaptiveWord
import all PowerGap.PaceLastPassArcStep
import all PowerGap.PaceLastPassArcWindow
import all PowerGap.PaceLastPassBalancedAdjoint
import all PowerGap.PaceLastPassBalancedPieces
import all PowerGap.PaceLastPassBiasedWord
import all PowerGap.PaceLastPassCheapScreen
import all PowerGap.PaceLastPassCircleKernel
import all PowerGap.PaceLastPassCoreCluster
import all PowerGap.PaceLastPassDesignAscent
import all PowerGap.PaceLastPassDiagonalNorm
import all PowerGap.PaceLastPassDiscAdvance
import all PowerGap.PaceLastPassDiscOrders
import all PowerGap.PaceLastPassDiscParseval
import all PowerGap.PaceLastPassDiscReturnTail
import all PowerGap.PaceLastPassDiscSlopes
import all PowerGap.PaceLastPassDisjointProduct
import all PowerGap.PaceLastPassEnergySpread
import all PowerGap.PaceLastPassFieldLine
import all PowerGap.PaceLastPassFieldReflection
import all PowerGap.PaceLastPassFieldSquareRecord
import all PowerGap.PaceLastPassFifthRemainder
import all PowerGap.PaceLastPassFittedScale
import all PowerGap.PaceLastPassFlatPair
import all PowerGap.PaceLastPassGramDisplacement
import all PowerGap.PaceLastPassGramTail
import all PowerGap.PaceLastPassGramTarget
import all PowerGap.PaceLastPassGramWeight
import all PowerGap.PaceLastPassIncidentPurity
import all PowerGap.PaceLastPassJoinedWeight
import all PowerGap.PaceLastPassKernelBase
import all PowerGap.PaceLastPassKernelCost
import all PowerGap.PaceLastPassLocalRigidity
import all PowerGap.PaceLastPassMaxPower
import all PowerGap.PaceLastPassMeetingPairs
import all PowerGap.PaceLastPassMixedDiagonal
import all PowerGap.PaceLastPassMixedEntry
import all PowerGap.PaceLastPassOneRemoval
import all PowerGap.PaceLastPassOrbitExclusion
import all PowerGap.PaceLastPassOrderInterpolator
import all PowerGap.PaceLastPassPairBranch
import all PowerGap.PaceLastPassPairSmallCost
import all PowerGap.PaceLastPassPairedErrors
import all PowerGap.PaceLastPassPartOrbit
import all PowerGap.PaceLastPassPhaseCluster
import all PowerGap.PaceLastPassPowerFilter
import all PowerGap.PaceLastPassPrelude
import all PowerGap.PaceLastPassProjectionCapture
import all PowerGap.PaceLastPassRayScore
import all PowerGap.PaceLastPassRealPhase
import all PowerGap.PaceLastPassRecord
import all PowerGap.PaceLastPassRectangularFactors
import all PowerGap.PaceLastPassRegroupSlot
import all PowerGap.PaceLastPassResponse
import all PowerGap.PaceLastPassRootAverage
import all PowerGap.PaceLastPassRotationMean
import all PowerGap.PaceLastPassSampleSelection
import all PowerGap.PaceLastPassScaledOverlap
import all PowerGap.PaceLastPassScaledRoom
import all PowerGap.PaceLastPassScreenTerm
import all PowerGap.PaceLastPassSelect
import all PowerGap.PaceLastPassShellCost
import all PowerGap.PaceLastPassSkewExpect
import all PowerGap.PaceLastPassStableSum
import all PowerGap.PaceLastPassStop
import all PowerGap.PaceLastPassSymmetricDegree
import all PowerGap.PaceLastPassTierFit
import all PowerGap.PaceLastPassTierSchedule
import all PowerGap.PaceLastPassTraceCost
import all PowerGap.PaceLastPassTransposeBlocks
import all PowerGap.PaceLastPassTripleTerms
import all PowerGap.PaceLastPassTurnTolerance
import all PowerGap.PaceLastPassTwoAscents
import all PowerGap.PaceLastPassWeightedDerivative
import all PowerGap.PaceMatTensor
import all PowerGap.PaceMeshReopen
import all PowerGap.PaceOpeningFamily
import all PowerGap.PacePaintSum
import all PowerGap.PacePartialOverlap
import all PowerGap.PacePowerClipped
import all PowerGap.PacePowerCorrelation
import all PowerGap.PaceRayPath
import all PowerGap.PaceRowContraction
import all PowerGap.PaceScreenExistence
import all PowerGap.PaceSeparateLists
import all PowerGap.PaceSixthLists
import all PowerGap.PaceSixthRemainder
import all PowerGap.PaceSixthTerms
import all PowerGap.PaceSliceBounds
import all PowerGap.PaceSlicePulse
import all PowerGap.PaceSliceWord
import all PowerGap.PaceSummandCore
import all PowerGap.PaceSummandWindow
import all PowerGap.PaceTermCentral
import all PowerGap.PaceTermFill
import all PowerGap.PaceTermReject
import all PowerGap.PaceThreeSlots
import all PowerGap.QuickAbelianScale
import all PowerGap.QuickAdaptiveStop
import all PowerGap.QuickAnchoredCover
import all PowerGap.QuickAngleSeparation
import all PowerGap.QuickArcPath
import all PowerGap.QuickArcRep
import all PowerGap.QuickArcWindow
import all PowerGap.QuickArrayWords
import all PowerGap.QuickBridgeRamsey
import all PowerGap.QuickBulkCycle
import all PowerGap.QuickCappedLoss
import all PowerGap.QuickCheapScreen
import all PowerGap.QuickCircleDeficit
import all PowerGap.QuickConjugateMoments
import all PowerGap.QuickCoreTrace
import all PowerGap.QuickCountingBlock
import all PowerGap.QuickCovariance
import all PowerGap.QuickDeepAdaptiveWord
import all PowerGap.QuickDeepArcStep
import all PowerGap.QuickDeepArcWindow
import all PowerGap.QuickDeepBalancedAdjoint
import all PowerGap.QuickDeepBalancedPieces
import all PowerGap.QuickDeepBiasedWord
import all PowerGap.QuickDeepCheapScreen
import all PowerGap.QuickDeepCircleKernel
import all PowerGap.QuickDeepCoreCluster
import all PowerGap.QuickDeepDesignAscent
import all PowerGap.QuickDeepDiagonalNorm
import all PowerGap.QuickDeepDiscAdvance
import all PowerGap.QuickDeepDiscOrders
import all PowerGap.QuickDeepDiscParseval
import all PowerGap.QuickDeepDiscReturnTail
import all PowerGap.QuickDeepDiscSlopes
import all PowerGap.QuickDeepDisjointProduct
import all PowerGap.QuickDeepEnergySpread
import all PowerGap.QuickDeepFieldLine
import all PowerGap.QuickDeepFieldReflection
import all PowerGap.QuickDeepFieldSquareRecord
import all PowerGap.QuickDeepFifthRemainder
import all PowerGap.QuickDeepFittedScale
import all PowerGap.QuickDeepFlatPair
import all PowerGap.QuickDeepGramDisplacement
import all PowerGap.QuickDeepGramTail
import all PowerGap.QuickDeepGramTarget
import all PowerGap.QuickDeepGramWeight
import all PowerGap.QuickDeepIncidentPurity
import all PowerGap.QuickDeepJoinedWeight
import all PowerGap.QuickDeepKernelBase
import all PowerGap.QuickDeepKernelCost
import all PowerGap.QuickDeepLocalRigidity
import all PowerGap.QuickDeepMaxPower
import all PowerGap.QuickDeepMeetingPairs
import all PowerGap.QuickDeepMixedDiagonal
import all PowerGap.QuickDeepMixedEntry
import all PowerGap.QuickDeepOneRemoval
import all PowerGap.QuickDeepOrbitExclusion
import all PowerGap.QuickDeepOrderInterpolator
import all PowerGap.QuickDeepPairBranch
import all PowerGap.QuickDeepPairSmallCost
import all PowerGap.QuickDeepPairedErrors
import all PowerGap.QuickDeepPartOrbit
import all PowerGap.QuickDeepPhaseCluster
import all PowerGap.QuickDeepPowerFilter
import all PowerGap.QuickDeepPrelude
import all PowerGap.QuickDeepProjectionCapture
import all PowerGap.QuickDeepRayScore
import all PowerGap.QuickDeepRealPhase
import all PowerGap.QuickDeepRecord
import all PowerGap.QuickDeepRectangularFactors
import all PowerGap.QuickDeepRegroupSlot
import all PowerGap.QuickDeepResponse
import all PowerGap.QuickDeepRootAverage
import all PowerGap.QuickDeepRotationMean
import all PowerGap.QuickDeepSampleSelection
import all PowerGap.QuickDeepScaledOverlap
import all PowerGap.QuickDeepScaledRoom
import all PowerGap.QuickDeepScreenTerm
import all PowerGap.QuickDeepSelect
import all PowerGap.QuickDeepShellCost
import all PowerGap.QuickDeepSkewExpect
import all PowerGap.QuickDeepStableSum
import all PowerGap.QuickDeepStop
import all PowerGap.QuickDeepSymmetricDegree
import all PowerGap.QuickDeepTierFit
import all PowerGap.QuickDeepTierSchedule
import all PowerGap.QuickDeepTraceCost
import all PowerGap.QuickDeepTransposeBlocks
import all PowerGap.QuickDeepTripleTerms
import all PowerGap.QuickDeepTurnTolerance
import all PowerGap.QuickDeepTwoAscents
import all PowerGap.QuickDeepWeightedDerivative
import all PowerGap.QuickDiagonalSum
import all PowerGap.QuickDiscComplex
import all PowerGap.QuickDiscRegular
import all PowerGap.QuickDiscReturnStart
import all PowerGap.QuickDiscShift
import all PowerGap.QuickFibreScore
import all PowerGap.QuickFieldColumn
import all PowerGap.QuickFifthVariance
import all PowerGap.QuickFirstMoment
import all PowerGap.QuickGaussianFour
import all PowerGap.QuickGramBulk
import all PowerGap.QuickGramCutoff
import all PowerGap.QuickGramMean
import all PowerGap.QuickGramOptionTrace
import all PowerGap.QuickGramTrace
import all PowerGap.QuickGramVacant
import all PowerGap.QuickJetRoom
import all PowerGap.QuickJetSeparation
import all PowerGap.QuickJoinedRule
import all PowerGap.QuickJointCluster
import all PowerGap.QuickKernelFlip
import all PowerGap.QuickKernelUnion
import all PowerGap.QuickLocalChunkCell
import all PowerGap.QuickLocalFitCount
import all PowerGap.QuickLocalLadder
import all PowerGap.QuickLocalProbes
import all PowerGap.QuickLongerAdaptiveWord
import all PowerGap.QuickLongerArcStep
import all PowerGap.QuickLongerArcWindow
import all PowerGap.QuickLongerBalancedAdjoint
import all PowerGap.QuickLongerBalancedPieces
import all PowerGap.QuickLongerBiasedWord
import all PowerGap.QuickLongerCheapScreen
import all PowerGap.QuickLongerCircleKernel
import all PowerGap.QuickLongerCoreCluster
import all PowerGap.QuickLongerDesignAscent
import all PowerGap.QuickLongerDiagonalNorm
import all PowerGap.QuickLongerDiscAdvance
import all PowerGap.QuickLongerDiscOrders
import all PowerGap.QuickLongerDiscParseval
import all PowerGap.QuickLongerDiscReturnTail
import all PowerGap.QuickLongerDiscSlopes
import all PowerGap.QuickLongerDisjointProduct
import all PowerGap.QuickLongerEnergySpread
import all PowerGap.QuickLongerFieldLine
import all PowerGap.QuickLongerFieldReflection
import all PowerGap.QuickLongerFieldSquareRecord
import all PowerGap.QuickLongerFifthRemainder
import all PowerGap.QuickLongerFittedScale
import all PowerGap.QuickLongerFlatPair
import all PowerGap.QuickLongerGramDisplacement
import all PowerGap.QuickLongerGramTail
import all PowerGap.QuickLongerGramTarget
import all PowerGap.QuickLongerGramWeight
import all PowerGap.QuickLongerIncidentPurity
import all PowerGap.QuickLongerJoinedWeight
import all PowerGap.QuickLongerKernelBase
import all PowerGap.QuickLongerKernelCost
import all PowerGap.QuickLongerLocalRigidity
import all PowerGap.QuickLongerMaxPower
import all PowerGap.QuickLongerMeetingPairs
import all PowerGap.QuickLongerMixedDiagonal
import all PowerGap.QuickLongerMixedEntry
import all PowerGap.QuickLongerOneRemoval
import all PowerGap.QuickLongerOrderInterpolator
import all PowerGap.QuickLongerPairBranch
import all PowerGap.QuickLongerPairSmallCost
import all PowerGap.QuickLongerPairedErrors
import all PowerGap.QuickLongerPartOrbit
import all PowerGap.QuickLongerPhaseCluster
import all PowerGap.QuickLongerPowerFilter
import all PowerGap.QuickLongerPrelude
import all PowerGap.QuickLongerProjectionCapture
import all PowerGap.QuickLongerRayScore
import all PowerGap.QuickLongerRealPhase
import all PowerGap.QuickLongerRecord
import all PowerGap.QuickLongerRectangularFactors
import all PowerGap.QuickLongerRegroupSlot
import all PowerGap.QuickLongerResponse
import all PowerGap.QuickLongerRootAverage
import all PowerGap.QuickLongerRotationMean
import all PowerGap.QuickLongerSampleSelection
import all PowerGap.QuickLongerScaledOverlap
import all PowerGap.QuickLongerScaledRoom
import all PowerGap.QuickLongerScreenTerm
import all PowerGap.QuickLongerSelect
import all PowerGap.QuickLongerShellCost
import all PowerGap.QuickLongerSkewExpect
import all PowerGap.QuickLongerStableSum
import all PowerGap.QuickLongerStop
import all PowerGap.QuickLongerSymmetricDegree
import all PowerGap.QuickLongerTierFit
import all PowerGap.QuickLongerTierSchedule
import all PowerGap.QuickLongerTraceCost
import all PowerGap.QuickLongerTransposeBlocks
import all PowerGap.QuickLongerTripleTerms
import all PowerGap.QuickLongerTurnTolerance
import all PowerGap.QuickLongerTwoAscents
import all PowerGap.QuickLongerWeightedDerivative
import all PowerGap.QuickLongerWidth
import all PowerGap.QuickMatTensor
import all PowerGap.QuickNearScalar
import all PowerGap.QuickOpeningWindow
import all PowerGap.QuickOrbitExclusion
import all PowerGap.QuickOrderInterpolator
import all PowerGap.QuickOutputIntegral
import all PowerGap.QuickPaintSum
import all PowerGap.QuickPairMass
import all PowerGap.QuickPartialMotion
import all PowerGap.QuickPartialOverlap
import all PowerGap.QuickPhaseAverage
import all PowerGap.QuickPlaneCommon
import all PowerGap.QuickPowerSieve
import all PowerGap.QuickProjectedSkew
import all PowerGap.QuickProjectionCapture
import all PowerGap.QuickPulseCommutator
import all PowerGap.QuickRadialField
import all PowerGap.QuickRankBlock
import all PowerGap.QuickRankUpgrade
import all PowerGap.QuickRawFit
import all PowerGap.QuickRayScore
import all PowerGap.QuickRemovalBudget
import all PowerGap.QuickRootFactors
import all PowerGap.QuickRowContraction
import all PowerGap.QuickScoreCost
import all PowerGap.QuickScoreOdds
import all PowerGap.QuickScoreRows
import all PowerGap.QuickScreenRow
import all PowerGap.QuickSeparateLists
import all PowerGap.QuickShieldedRule
import all PowerGap.QuickSignedNoise
import all PowerGap.QuickSixthLists
import all PowerGap.QuickSixthRemainder
import all PowerGap.QuickSixthTerms
import all PowerGap.QuickSliceAlign
import all PowerGap.QuickSliceComplex
import all PowerGap.QuickSliceFourth
import all PowerGap.QuickSlotTest
import all PowerGap.QuickSmallInitial
import all PowerGap.QuickSparseProjection
import all PowerGap.QuickSpectralMinor
import all PowerGap.QuickSphericalCode
import all PowerGap.QuickSpreadRise
import all PowerGap.QuickSquareCount
import all PowerGap.QuickSteadyLedger
import all PowerGap.QuickSummandActions
import all PowerGap.QuickSummandPopulation
import all PowerGap.QuickSummandTotal
import all PowerGap.QuickSymLaw
import all PowerGap.QuickSymmetricDegree
import all PowerGap.QuickTermBoth
import all PowerGap.QuickTermClock
import all PowerGap.QuickTermEnd
import all PowerGap.QuickTermPrice
import all PowerGap.QuickThreeSlots
import all PowerGap.QuickTierRemoval
import all PowerGap.QuickTwiceInserts
import all PowerGap.QuickTwoAscents
import all PowerGap.QuickWalshFreeze
import all PowerGap.QuickWalshTags
import all PowerGap.QuickWeakScale
import all PowerGap.QuickWindowPayments
import all PowerGap.QuickWordTest
import all PowerGap.RangeFiveScale
import all PowerGap.RangeFourScale
import all PowerGap.RangeSevenScale
import all PowerGap.RangeSixScale
import all PowerGap.ShiftedAbelianScale
import all PowerGap.ShiftedAdaptiveStop
import all PowerGap.ShiftedAnchoredCover
import all PowerGap.ShiftedAngleSeparation
import all PowerGap.ShiftedArcNet
import all PowerGap.ShiftedArcPath
import all PowerGap.ShiftedArcRep
import all PowerGap.ShiftedArrayWords
import all PowerGap.ShiftedBridgeOrbit
import all PowerGap.ShiftedBulkCycle
import all PowerGap.ShiftedCappedLoss
import all PowerGap.ShiftedCircleDeficit
import all PowerGap.ShiftedConjugateMoments
import all PowerGap.ShiftedCoreTrace
import all PowerGap.ShiftedCountingBlock
import all PowerGap.ShiftedCovariance
import all PowerGap.ShiftedDeepAdaptiveWord
import all PowerGap.ShiftedDeepArcStep
import all PowerGap.ShiftedDeepArcWindow
import all PowerGap.ShiftedDeepBalancedAdjoint
import all PowerGap.ShiftedDeepBalancedPieces
import all PowerGap.ShiftedDeepBiasedWord
import all PowerGap.ShiftedDeepCheapScreen
import all PowerGap.ShiftedDeepCircleKernel
import all PowerGap.ShiftedDeepCoreCluster
import all PowerGap.ShiftedDeepDesignAscent
import all PowerGap.ShiftedDeepDiagonalNorm
import all PowerGap.ShiftedDeepDiscAdvance
import all PowerGap.ShiftedDeepDiscOrders
import all PowerGap.ShiftedDeepDiscParseval
import all PowerGap.ShiftedDeepDiscReturnTail
import all PowerGap.ShiftedDeepDiscSlopes
import all PowerGap.ShiftedDeepDisjointProduct
import all PowerGap.ShiftedDeepEnergySpread
import all PowerGap.ShiftedDeepFieldLine
import all PowerGap.ShiftedDeepFieldReflection
import all PowerGap.ShiftedDeepFieldSquareRecord
import all PowerGap.ShiftedDeepFifthRemainder
import all PowerGap.ShiftedDeepFittedScale
import all PowerGap.ShiftedDeepFlatPair
import all PowerGap.ShiftedDeepGramDisplacement
import all PowerGap.ShiftedDeepGramTail
import all PowerGap.ShiftedDeepGramTarget
import all PowerGap.ShiftedDeepGramWeight
import all PowerGap.ShiftedDeepIncidentPurity
import all PowerGap.ShiftedDeepJoinedWeight
import all PowerGap.ShiftedDeepKernelBase
import all PowerGap.ShiftedDeepKernelCost
import all PowerGap.ShiftedDeepLocalRigidity
import all PowerGap.ShiftedDeepMaxPower
import all PowerGap.ShiftedDeepMeetingPairs
import all PowerGap.ShiftedDeepMixedDiagonal
import all PowerGap.ShiftedDeepMixedEntry
import all PowerGap.ShiftedDeepOneRemoval
import all PowerGap.ShiftedDeepOrbitExclusion
import all PowerGap.ShiftedDeepOrderInterpolator
import all PowerGap.ShiftedDeepPairBranch
import all PowerGap.ShiftedDeepPairSmallCost
import all PowerGap.ShiftedDeepPairedErrors
import all PowerGap.ShiftedDeepPartOrbit
import all PowerGap.ShiftedDeepPhaseCluster
import all PowerGap.ShiftedDeepPowerFilter
import all PowerGap.ShiftedDeepPrelude
import all PowerGap.ShiftedDeepProjectionCapture
import all PowerGap.ShiftedDeepRayScore
import all PowerGap.ShiftedDeepRealPhase
import all PowerGap.ShiftedDeepRecord
import all PowerGap.ShiftedDeepRectangularFactors
import all PowerGap.ShiftedDeepRegroupSlot
import all PowerGap.ShiftedDeepResponse
import all PowerGap.ShiftedDeepRootAverage
import all PowerGap.ShiftedDeepRotationMean
import all PowerGap.ShiftedDeepSampleSelection
import all PowerGap.ShiftedDeepScaledOverlap
import all PowerGap.ShiftedDeepScaledRoom
import all PowerGap.ShiftedDeepScreenTerm
import all PowerGap.ShiftedDeepSelect
import all PowerGap.ShiftedDeepShellCost
import all PowerGap.ShiftedDeepSkewExpect
import all PowerGap.ShiftedDeepStableSum
import all PowerGap.ShiftedDeepStop
import all PowerGap.ShiftedDeepSymmetricDegree
import all PowerGap.ShiftedDeepTierFit
import all PowerGap.ShiftedDeepTierSchedule
import all PowerGap.ShiftedDeepTraceCost
import all PowerGap.ShiftedDeepTransposeBlocks
import all PowerGap.ShiftedDeepTripleTerms
import all PowerGap.ShiftedDeepTurnTolerance
import all PowerGap.ShiftedDeepTwoAscents
import all PowerGap.ShiftedDeepWeightedDerivative
import all PowerGap.ShiftedDiagonalSum
import all PowerGap.ShiftedDiscComplex
import all PowerGap.ShiftedDiscRegular
import all PowerGap.ShiftedDiscReturnStart
import all PowerGap.ShiftedDiscShift
import all PowerGap.ShiftedFibreScore
import all PowerGap.ShiftedFieldColumn
import all PowerGap.ShiftedFifthVariance
import all PowerGap.ShiftedFirstMoment
import all PowerGap.ShiftedGaussianFour
import all PowerGap.ShiftedGramBulk
import all PowerGap.ShiftedGramCutoff
import all PowerGap.ShiftedGramMean
import all PowerGap.ShiftedGramOptionTrace
import all PowerGap.ShiftedGramTrace
import all PowerGap.ShiftedGramVacant
import all PowerGap.ShiftedJetRoom
import all PowerGap.ShiftedJetSeparation
import all PowerGap.ShiftedJoinedRule
import all PowerGap.ShiftedJointCluster
import all PowerGap.ShiftedKernelFlip
import all PowerGap.ShiftedKernelUnion
import all PowerGap.ShiftedLastPassAdaptiveWord
import all PowerGap.ShiftedLastPassArcStep
import all PowerGap.ShiftedLastPassArcWindow
import all PowerGap.ShiftedLastPassBalancedAdjoint
import all PowerGap.ShiftedLastPassBalancedPieces
import all PowerGap.ShiftedLastPassBiasedWord
import all PowerGap.ShiftedLastPassCheapScreen
import all PowerGap.ShiftedLastPassCircleKernel
import all PowerGap.ShiftedLastPassCoreCluster
import all PowerGap.ShiftedLastPassDesignAscent
import all PowerGap.ShiftedLastPassDiagonalNorm
import all PowerGap.ShiftedLastPassDiscAdvance
import all PowerGap.ShiftedLastPassDiscOrders
import all PowerGap.ShiftedLastPassDiscParseval
import all PowerGap.ShiftedLastPassDiscReturnTail
import all PowerGap.ShiftedLastPassDiscSlopes
import all PowerGap.ShiftedLastPassDisjointProduct
import all PowerGap.ShiftedLastPassEnergySpread
import all PowerGap.ShiftedLastPassFieldLine
import all PowerGap.ShiftedLastPassFieldReflection
import all PowerGap.ShiftedLastPassFieldSquareRecord
import all PowerGap.ShiftedLastPassFifthRemainder
import all PowerGap.ShiftedLastPassFittedScale
import all PowerGap.ShiftedLastPassFlatPair
import all PowerGap.ShiftedLastPassGramDisplacement
import all PowerGap.ShiftedLastPassGramTail
import all PowerGap.ShiftedLastPassGramTarget
import all PowerGap.ShiftedLastPassGramWeight
import all PowerGap.ShiftedLastPassIncidentPurity
import all PowerGap.ShiftedLastPassJoinedWeight
import all PowerGap.ShiftedLastPassKernelBase
import all PowerGap.ShiftedLastPassKernelCost
import all PowerGap.ShiftedLastPassLocalRigidity
import all PowerGap.ShiftedLastPassMaxPower
import all PowerGap.ShiftedLastPassMeetingPairs
import all PowerGap.ShiftedLastPassMixedDiagonal
import all PowerGap.ShiftedLastPassMixedEntry
import all PowerGap.ShiftedLastPassOneRemoval
import all PowerGap.ShiftedLastPassOrbitExclusion
import all PowerGap.ShiftedLastPassOrderInterpolator
import all PowerGap.ShiftedLastPassPairBranch
import all PowerGap.ShiftedLastPassPairSmallCost
import all PowerGap.ShiftedLastPassPairedErrors
import all PowerGap.ShiftedLastPassPartOrbit
import all PowerGap.ShiftedLastPassPhaseCluster
import all PowerGap.ShiftedLastPassPowerFilter
import all PowerGap.ShiftedLastPassPrelude
import all PowerGap.ShiftedLastPassProjectionCapture
import all PowerGap.ShiftedLastPassRayScore
import all PowerGap.ShiftedLastPassRealPhase
import all PowerGap.ShiftedLastPassRecord
import all PowerGap.ShiftedLastPassRectangularFactors
import all PowerGap.ShiftedLastPassRegroupSlot
import all PowerGap.ShiftedLastPassResponse
import all PowerGap.ShiftedLastPassRootAverage
import all PowerGap.ShiftedLastPassRotationMean
import all PowerGap.ShiftedLastPassSampleSelection
import all PowerGap.ShiftedLastPassScaledOverlap
import all PowerGap.ShiftedLastPassScaledRoom
import all PowerGap.ShiftedLastPassScreenTerm
import all PowerGap.ShiftedLastPassSelect
import all PowerGap.ShiftedLastPassShellCost
import all PowerGap.ShiftedLastPassSkewExpect
import all PowerGap.ShiftedLastPassStableSum
import all PowerGap.ShiftedLastPassStop
import all PowerGap.ShiftedLastPassSymmetricDegree
import all PowerGap.ShiftedLastPassTierFit
import all PowerGap.ShiftedLastPassTierSchedule
import all PowerGap.ShiftedLastPassTraceCost
import all PowerGap.ShiftedLastPassTransposeBlocks
import all PowerGap.ShiftedLastPassTripleTerms
import all PowerGap.ShiftedLastPassTurnTolerance
import all PowerGap.ShiftedLastPassTwoAscents
import all PowerGap.ShiftedLastPassWeightedDerivative
import all PowerGap.ShiftedLocalChunkCell
import all PowerGap.ShiftedLocalFitCount
import all PowerGap.ShiftedLocalLadder
import all PowerGap.ShiftedLocalProbes
import all PowerGap.ShiftedLongerAdaptiveWord
import all PowerGap.ShiftedLongerArcStep
import all PowerGap.ShiftedLongerArcWindow
import all PowerGap.ShiftedLongerBalancedAdjoint
import all PowerGap.ShiftedLongerBalancedPieces
import all PowerGap.ShiftedLongerBiasedWord
import all PowerGap.ShiftedLongerCheapScreen
import all PowerGap.ShiftedLongerCircleKernel
import all PowerGap.ShiftedLongerCoreCluster
import all PowerGap.ShiftedLongerDesignAscent
import all PowerGap.ShiftedLongerDiagonalNorm
import all PowerGap.ShiftedLongerDiscAdvance
import all PowerGap.ShiftedLongerDiscOrders
import all PowerGap.ShiftedLongerDiscParseval
import all PowerGap.ShiftedLongerDiscReturnTail
import all PowerGap.ShiftedLongerDiscSlopes
import all PowerGap.ShiftedLongerDisjointProduct
import all PowerGap.ShiftedLongerEnergySpread
import all PowerGap.ShiftedLongerFieldLine
import all PowerGap.ShiftedLongerFieldReflection
import all PowerGap.ShiftedLongerFieldSquareRecord
import all PowerGap.ShiftedLongerFifthRemainder
import all PowerGap.ShiftedLongerFittedScale
import all PowerGap.ShiftedLongerFlatPair
import all PowerGap.ShiftedLongerGramDisplacement
import all PowerGap.ShiftedLongerGramTail
import all PowerGap.ShiftedLongerGramTarget
import all PowerGap.ShiftedLongerGramWeight
import all PowerGap.ShiftedLongerIncidentPurity
import all PowerGap.ShiftedLongerJoinedWeight
import all PowerGap.ShiftedLongerKernelBase
import all PowerGap.ShiftedLongerKernelCost
import all PowerGap.ShiftedLongerLocalRigidity
import all PowerGap.ShiftedLongerMaxPower
import all PowerGap.ShiftedLongerMeetingPairs
import all PowerGap.ShiftedLongerMixedDiagonal
import all PowerGap.ShiftedLongerMixedEntry
import all PowerGap.ShiftedLongerOneRemoval
import all PowerGap.ShiftedLongerOrderInterpolator
import all PowerGap.ShiftedLongerPairBranch
import all PowerGap.ShiftedLongerPairSmallCost
import all PowerGap.ShiftedLongerPairedErrors
import all PowerGap.ShiftedLongerPartOrbit
import all PowerGap.ShiftedLongerPhaseCluster
import all PowerGap.ShiftedLongerPowerFilter
import all PowerGap.ShiftedLongerPrelude
import all PowerGap.ShiftedLongerProjectionCapture
import all PowerGap.ShiftedLongerRayScore
import all PowerGap.ShiftedLongerRealPhase
import all PowerGap.ShiftedLongerRecord
import all PowerGap.ShiftedLongerRectangularFactors
import all PowerGap.ShiftedLongerRegroupSlot
import all PowerGap.ShiftedLongerResponse
import all PowerGap.ShiftedLongerRootAverage
import all PowerGap.ShiftedLongerRotationMean
import all PowerGap.ShiftedLongerSampleSelection
import all PowerGap.ShiftedLongerScaledOverlap
import all PowerGap.ShiftedLongerScaledRoom
import all PowerGap.ShiftedLongerScreenTerm
import all PowerGap.ShiftedLongerSelect
import all PowerGap.ShiftedLongerShellCost
import all PowerGap.ShiftedLongerSkewExpect
import all PowerGap.ShiftedLongerStableSum
import all PowerGap.ShiftedLongerStop
import all PowerGap.ShiftedLongerSymmetricDegree
import all PowerGap.ShiftedLongerTierFit
import all PowerGap.ShiftedLongerTierSchedule
import all PowerGap.ShiftedLongerTraceCost
import all PowerGap.ShiftedLongerTransposeBlocks
import all PowerGap.ShiftedLongerTripleTerms
import all PowerGap.ShiftedLongerTurnTolerance
import all PowerGap.ShiftedLongerTwoAscents
import all PowerGap.ShiftedLongerWeightedDerivative
import all PowerGap.ShiftedLongerWidth
import all PowerGap.ShiftedMatTensor
import all PowerGap.ShiftedNearScalar
import all PowerGap.ShiftedOpeningSafe
import all PowerGap.ShiftedOrbitExclusion
import all PowerGap.ShiftedOrderInterpolator
import all PowerGap.ShiftedOutputIntegral
import all PowerGap.ShiftedPaintSum
import all PowerGap.ShiftedPairMass
import all PowerGap.ShiftedPartialMotion
import all PowerGap.ShiftedPartialOverlap
import all PowerGap.ShiftedPhaseAverage
import all PowerGap.ShiftedPlaneCommon
import all PowerGap.ShiftedPowerCorrelation
import all PowerGap.ShiftedPowerSieve
import all PowerGap.ShiftedProjectedSkew
import all PowerGap.ShiftedProjectionCapture
import all PowerGap.ShiftedPulseCommutator
import all PowerGap.ShiftedRadialField
import all PowerGap.ShiftedRankBlock
import all PowerGap.ShiftedRankUpgrade
import all PowerGap.ShiftedRawFit
import all PowerGap.ShiftedRayScore
import all PowerGap.ShiftedRemovalBudget
import all PowerGap.ShiftedRowContraction
import all PowerGap.ShiftedScoreCost
import all PowerGap.ShiftedScoreOdds
import all PowerGap.ShiftedScoreRows
import all PowerGap.ShiftedScreenExistence
import all PowerGap.ShiftedScreenRow
import all PowerGap.ShiftedSeparateLists
import all PowerGap.ShiftedShieldedRule
import all PowerGap.ShiftedSignedNoise
import all PowerGap.ShiftedSixthLists
import all PowerGap.ShiftedSixthRemainder
import all PowerGap.ShiftedSixthTerms
import all PowerGap.ShiftedSliceBounds
import all PowerGap.ShiftedSlicePulse
import all PowerGap.ShiftedSliceWord
import all PowerGap.ShiftedSlotTest
import all PowerGap.ShiftedSmallInitial
import all PowerGap.ShiftedSparseProjection
import all PowerGap.ShiftedSpectralMinor
import all PowerGap.ShiftedSphericalCode
import all PowerGap.ShiftedSpreadRise
import all PowerGap.ShiftedSquareCount
import all PowerGap.ShiftedSteadyLedger
import all PowerGap.ShiftedSummandActions
import all PowerGap.ShiftedSummandCore
import all PowerGap.ShiftedSummandWindow
import all PowerGap.ShiftedSymLaw
import all PowerGap.ShiftedSymmetricDegree
import all PowerGap.ShiftedTermMass
import all PowerGap.ShiftedTermOuter
import all PowerGap.ShiftedTermPrice
import all PowerGap.ShiftedTermReject
import all PowerGap.ShiftedThreeSlots
import all PowerGap.ShiftedTierRemoval
import all PowerGap.ShiftedTraceClip
import all PowerGap.ShiftedTwiceInserts
import all PowerGap.ShiftedTwoAscents
import all PowerGap.ShiftedWalshFreeze
import all PowerGap.ShiftedWalshTags
import all PowerGap.ShiftedWeakScale
import all PowerGap.ShiftedWordTest
import all PowerGap.ShorterBridgeStart
import all PowerGap.ShorterDeepAdaptiveWord
import all PowerGap.ShorterDeepArcStep
import all PowerGap.ShorterDeepArcWindow
import all PowerGap.ShorterDeepBalancedAdjoint
import all PowerGap.ShorterDeepBalancedPieces
import all PowerGap.ShorterDeepBiasedWord
import all PowerGap.ShorterDeepCheapScreen
import all PowerGap.ShorterDeepCircleKernel
import all PowerGap.ShorterDeepCoreCluster
import all PowerGap.ShorterDeepDesignAscent
import all PowerGap.ShorterDeepDiagonalNorm
import all PowerGap.ShorterDeepDiscAdvance
import all PowerGap.ShorterDeepDiscOrders
import all PowerGap.ShorterDeepDiscParseval
import all PowerGap.ShorterDeepDiscReturnTail
import all PowerGap.ShorterDeepDiscSlopes
import all PowerGap.ShorterDeepDisjointProduct
import all PowerGap.ShorterDeepEnergySpread
import all PowerGap.ShorterDeepFieldLine
import all PowerGap.ShorterDeepFieldReflection
import all PowerGap.ShorterDeepFieldSquareRecord
import all PowerGap.ShorterDeepFifthRemainder
import all PowerGap.ShorterDeepFittedScale
import all PowerGap.ShorterDeepFlatPair
import all PowerGap.ShorterDeepGramDisplacement
import all PowerGap.ShorterDeepGramTail
import all PowerGap.ShorterDeepGramTarget
import all PowerGap.ShorterDeepGramWeight
import all PowerGap.ShorterDeepIncidentPurity
import all PowerGap.ShorterDeepJoinedWeight
import all PowerGap.ShorterDeepKernelBase
import all PowerGap.ShorterDeepKernelCost
import all PowerGap.ShorterDeepLocalRigidity
import all PowerGap.ShorterDeepMaxPower
import all PowerGap.ShorterDeepMeetingPairs
import all PowerGap.ShorterDeepMixedDiagonal
import all PowerGap.ShorterDeepMixedEntry
import all PowerGap.ShorterDeepOneRemoval
import all PowerGap.ShorterDeepOrbitExclusion
import all PowerGap.ShorterDeepOrderInterpolator
import all PowerGap.ShorterDeepPairBranch
import all PowerGap.ShorterDeepPairSmallCost
import all PowerGap.ShorterDeepPairedErrors
import all PowerGap.ShorterDeepPartOrbit
import all PowerGap.ShorterDeepPhaseCluster
import all PowerGap.ShorterDeepPowerFilter
import all PowerGap.ShorterDeepPrelude
import all PowerGap.ShorterDeepProjectionCapture
import all PowerGap.ShorterDeepRayScore
import all PowerGap.ShorterDeepRealPhase
import all PowerGap.ShorterDeepRecord
import all PowerGap.ShorterDeepRectangularFactors
import all PowerGap.ShorterDeepRegroupSlot
import all PowerGap.ShorterDeepResponse
import all PowerGap.ShorterDeepRootAverage
import all PowerGap.ShorterDeepRotationMean
import all PowerGap.ShorterDeepSampleSelection
import all PowerGap.ShorterDeepScaledOverlap
import all PowerGap.ShorterDeepScaledRoom
import all PowerGap.ShorterDeepScreenTerm
import all PowerGap.ShorterDeepSelect
import all PowerGap.ShorterDeepShellCost
import all PowerGap.ShorterDeepSkewExpect
import all PowerGap.ShorterDeepStableSum
import all PowerGap.ShorterDeepStop
import all PowerGap.ShorterDeepSymmetricDegree
import all PowerGap.ShorterDeepTierFit
import all PowerGap.ShorterDeepTierSchedule
import all PowerGap.ShorterDeepTraceCost
import all PowerGap.ShorterDeepTransposeBlocks
import all PowerGap.ShorterDeepTripleTerms
import all PowerGap.ShorterDeepTurnTolerance
import all PowerGap.ShorterDeepTwoAscents
import all PowerGap.ShorterDeepWeightedDerivative
import all PowerGap.ShorterFifthVariance
import all PowerGap.ShorterFourthTrace
import all PowerGap.ShorterGapConflict
import all PowerGap.ShorterGapImages
import all PowerGap.ShorterGramMean
import all PowerGap.ShorterKernelLoss
import all PowerGap.ShorterLastPassAdaptiveWord
import all PowerGap.ShorterLastPassArcStep
import all PowerGap.ShorterLastPassArcWindow
import all PowerGap.ShorterLastPassBalancedAdjoint
import all PowerGap.ShorterLastPassBalancedPieces
import all PowerGap.ShorterLastPassBiasedWord
import all PowerGap.ShorterLastPassCheapScreen
import all PowerGap.ShorterLastPassCircleKernel
import all PowerGap.ShorterLastPassCoreCluster
import all PowerGap.ShorterLastPassDesignAscent
import all PowerGap.ShorterLastPassDiagonalNorm
import all PowerGap.ShorterLastPassDiscAdvance
import all PowerGap.ShorterLastPassDiscOrders
import all PowerGap.ShorterLastPassDiscParseval
import all PowerGap.ShorterLastPassDiscReturnTail
import all PowerGap.ShorterLastPassDiscSlopes
import all PowerGap.ShorterLastPassDisjointProduct
import all PowerGap.ShorterLastPassEnergySpread
import all PowerGap.ShorterLastPassFieldLine
import all PowerGap.ShorterLastPassFieldReflection
import all PowerGap.ShorterLastPassFieldSquareRecord
import all PowerGap.ShorterLastPassFifthRemainder
import all PowerGap.ShorterLastPassFittedScale
import all PowerGap.ShorterLastPassFlatPair
import all PowerGap.ShorterLastPassGramDisplacement
import all PowerGap.ShorterLastPassGramTail
import all PowerGap.ShorterLastPassGramTarget
import all PowerGap.ShorterLastPassGramWeight
import all PowerGap.ShorterLastPassIncidentPurity
import all PowerGap.ShorterLastPassJoinedWeight
import all PowerGap.ShorterLastPassKernelBase
import all PowerGap.ShorterLastPassKernelCost
import all PowerGap.ShorterLastPassLocalRigidity
import all PowerGap.ShorterLastPassMaxPower
import all PowerGap.ShorterLastPassMeetingPairs
import all PowerGap.ShorterLastPassMixedDiagonal
import all PowerGap.ShorterLastPassMixedEntry
import all PowerGap.ShorterLastPassOneRemoval
import all PowerGap.ShorterLastPassOrbitExclusion
import all PowerGap.ShorterLastPassOrderInterpolator
import all PowerGap.ShorterLastPassPairBranch
import all PowerGap.ShorterLastPassPairSmallCost
import all PowerGap.ShorterLastPassPairedErrors
import all PowerGap.ShorterLastPassPartOrbit
import all PowerGap.ShorterLastPassPhaseCluster
import all PowerGap.ShorterLastPassPowerFilter
import all PowerGap.ShorterLastPassPrelude
import all PowerGap.ShorterLastPassProjectionCapture
import all PowerGap.ShorterLastPassRayScore
import all PowerGap.ShorterLastPassRealPhase
import all PowerGap.ShorterLastPassRecord
import all PowerGap.ShorterLastPassRectangularFactors
import all PowerGap.ShorterLastPassRegroupSlot
import all PowerGap.ShorterLastPassResponse
import all PowerGap.ShorterLastPassRootAverage
import all PowerGap.ShorterLastPassRotationMean
import all PowerGap.ShorterLastPassSampleSelection
import all PowerGap.ShorterLastPassScaledOverlap
import all PowerGap.ShorterLastPassScaledRoom
import all PowerGap.ShorterLastPassScreenTerm
import all PowerGap.ShorterLastPassSelect
import all PowerGap.ShorterLastPassShellCost
import all PowerGap.ShorterLastPassSkewExpect
import all PowerGap.ShorterLastPassStableSum
import all PowerGap.ShorterLastPassStop
import all PowerGap.ShorterLastPassSymmetricDegree
import all PowerGap.ShorterLastPassTierFit
import all PowerGap.ShorterLastPassTierSchedule
import all PowerGap.ShorterLastPassTraceCost
import all PowerGap.ShorterLastPassTransposeBlocks
import all PowerGap.ShorterLastPassTripleTerms
import all PowerGap.ShorterLastPassTurnTolerance
import all PowerGap.ShorterLastPassTwoAscents
import all PowerGap.ShorterLastPassWeightedDerivative
import all PowerGap.ShorterLineFit
import all PowerGap.ShorterMatTensor
import all PowerGap.ShorterOpeningOrbit
import all PowerGap.ShorterPaintSum
import all PowerGap.ShorterPartialOverlap
import all PowerGap.ShorterRowContraction
import all PowerGap.ShorterScoreRoom
import all PowerGap.ShorterScreenRank
import all PowerGap.ShorterSecondAscent
import all PowerGap.ShorterSeparateLists
import all PowerGap.ShorterSixthLists
import all PowerGap.ShorterSixthRemainder
import all PowerGap.ShorterSixthTerms
import all PowerGap.ShorterSliceEntries
import all PowerGap.ShorterSliceSlots
import all PowerGap.ShorterSummandNoStart
import all PowerGap.ShorterTermAllClose
import all PowerGap.ShorterTermCount
import all PowerGap.ShorterTermFees
import all PowerGap.ShorterTermRadius
import all PowerGap.ShorterThreeSlots
import all PowerGap.SuccinctAbelianScale
import all PowerGap.SuccinctAdaptiveSquare
import all PowerGap.SuccinctAnchoredCover
import all PowerGap.SuccinctAngleSeparation
import all PowerGap.SuccinctArcPrecision
import all PowerGap.SuccinctArcRep
import all PowerGap.SuccinctArrayWords
import all PowerGap.SuccinctBulkCycle
import all PowerGap.SuccinctCappedLoss
import all PowerGap.SuccinctCircleDeficit
import all PowerGap.SuccinctConjugateMoments
import all PowerGap.SuccinctCoreTrace
import all PowerGap.SuccinctCountingBlock
import all PowerGap.SuccinctCovariance
import all PowerGap.SuccinctDeepAdaptiveWord
import all PowerGap.SuccinctDeepArcStep
import all PowerGap.SuccinctDeepArcWindow
import all PowerGap.SuccinctDeepBalancedAdjoint
import all PowerGap.SuccinctDeepBalancedPieces
import all PowerGap.SuccinctDeepBiasedWord
import all PowerGap.SuccinctDeepCheapScreen
import all PowerGap.SuccinctDeepCircleKernel
import all PowerGap.SuccinctDeepCoreCluster
import all PowerGap.SuccinctDeepDesignAscent
import all PowerGap.SuccinctDeepDiagonalNorm
import all PowerGap.SuccinctDeepDiscAdvance
import all PowerGap.SuccinctDeepDiscOrders
import all PowerGap.SuccinctDeepDiscParseval
import all PowerGap.SuccinctDeepDiscReturnTail
import all PowerGap.SuccinctDeepDiscSlopes
import all PowerGap.SuccinctDeepDisjointProduct
import all PowerGap.SuccinctDeepEnergySpread
import all PowerGap.SuccinctDeepFieldLine
import all PowerGap.SuccinctDeepFieldReflection
import all PowerGap.SuccinctDeepFieldSquareRecord
import all PowerGap.SuccinctDeepFifthRemainder
import all PowerGap.SuccinctDeepFittedScale
import all PowerGap.SuccinctDeepFlatPair
import all PowerGap.SuccinctDeepGramDisplacement
import all PowerGap.SuccinctDeepGramTail
import all PowerGap.SuccinctDeepGramTarget
import all PowerGap.SuccinctDeepGramWeight
import all PowerGap.SuccinctDeepIncidentPurity
import all PowerGap.SuccinctDeepJoinedWeight
import all PowerGap.SuccinctDeepKernelBase
import all PowerGap.SuccinctDeepKernelCost
import all PowerGap.SuccinctDeepLocalRigidity
import all PowerGap.SuccinctDeepMaxPower
import all PowerGap.SuccinctDeepMeetingPairs
import all PowerGap.SuccinctDeepMixedDiagonal
import all PowerGap.SuccinctDeepMixedEntry
import all PowerGap.SuccinctDeepOneRemoval
import all PowerGap.SuccinctDeepOrbitExclusion
import all PowerGap.SuccinctDeepOrderInterpolator
import all PowerGap.SuccinctDeepPairBranch
import all PowerGap.SuccinctDeepPairSmallCost
import all PowerGap.SuccinctDeepPairedErrors
import all PowerGap.SuccinctDeepPartOrbit
import all PowerGap.SuccinctDeepPhaseCluster
import all PowerGap.SuccinctDeepPowerFilter
import all PowerGap.SuccinctDeepPrelude
import all PowerGap.SuccinctDeepProjectionCapture
import all PowerGap.SuccinctDeepRayScore
import all PowerGap.SuccinctDeepRealPhase
import all PowerGap.SuccinctDeepRecord
import all PowerGap.SuccinctDeepRectangularFactors
import all PowerGap.SuccinctDeepRegroupSlot
import all PowerGap.SuccinctDeepResponse
import all PowerGap.SuccinctDeepRootAverage
import all PowerGap.SuccinctDeepRotationMean
import all PowerGap.SuccinctDeepSampleSelection
import all PowerGap.SuccinctDeepScaledOverlap
import all PowerGap.SuccinctDeepScaledRoom
import all PowerGap.SuccinctDeepScreenTerm
import all PowerGap.SuccinctDeepSelect
import all PowerGap.SuccinctDeepShellCost
import all PowerGap.SuccinctDeepSkewExpect
import all PowerGap.SuccinctDeepStableSum
import all PowerGap.SuccinctDeepStop
import all PowerGap.SuccinctDeepSymmetricDegree
import all PowerGap.SuccinctDeepTierFit
import all PowerGap.SuccinctDeepTierSchedule
import all PowerGap.SuccinctDeepTraceCost
import all PowerGap.SuccinctDeepTransposeBlocks
import all PowerGap.SuccinctDeepTripleTerms
import all PowerGap.SuccinctDeepTurnTolerance
import all PowerGap.SuccinctDeepTwoAscents
import all PowerGap.SuccinctDeepWeightedDerivative
import all PowerGap.SuccinctDiagonalSum
import all PowerGap.SuccinctDiscComplex
import all PowerGap.SuccinctDiscRegular
import all PowerGap.SuccinctDiscReturnStart
import all PowerGap.SuccinctDiscShift
import all PowerGap.SuccinctFibreScore
import all PowerGap.SuccinctFieldColumn
import all PowerGap.SuccinctFifthVariance
import all PowerGap.SuccinctFirstMoment
import all PowerGap.SuccinctGaussianFour
import all PowerGap.SuccinctGramBulk
import all PowerGap.SuccinctGramCutoff
import all PowerGap.SuccinctGramMean
import all PowerGap.SuccinctGramOptionTrace
import all PowerGap.SuccinctGramTrace
import all PowerGap.SuccinctGramVacant
import all PowerGap.SuccinctJetRoom
import all PowerGap.SuccinctJetSeparation
import all PowerGap.SuccinctJoinedRule
import all PowerGap.SuccinctJointCluster
import all PowerGap.SuccinctKernelFlip
import all PowerGap.SuccinctKernelUnion
import all PowerGap.SuccinctLastPassAdaptiveWord
import all PowerGap.SuccinctLastPassArcStep
import all PowerGap.SuccinctLastPassArcWindow
import all PowerGap.SuccinctLastPassBalancedAdjoint
import all PowerGap.SuccinctLastPassBalancedPieces
import all PowerGap.SuccinctLastPassBiasedWord
import all PowerGap.SuccinctLastPassCheapScreen
import all PowerGap.SuccinctLastPassCircleKernel
import all PowerGap.SuccinctLastPassCoreCluster
import all PowerGap.SuccinctLastPassDesignAscent
import all PowerGap.SuccinctLastPassDiagonalNorm
import all PowerGap.SuccinctLastPassDiscAdvance
import all PowerGap.SuccinctLastPassDiscOrders
import all PowerGap.SuccinctLastPassDiscParseval
import all PowerGap.SuccinctLastPassDiscReturnTail
import all PowerGap.SuccinctLastPassDiscSlopes
import all PowerGap.SuccinctLastPassDisjointProduct
import all PowerGap.SuccinctLastPassEnergySpread
import all PowerGap.SuccinctLastPassFieldLine
import all PowerGap.SuccinctLastPassFieldReflection
import all PowerGap.SuccinctLastPassFieldSquareRecord
import all PowerGap.SuccinctLastPassFifthRemainder
import all PowerGap.SuccinctLastPassFittedScale
import all PowerGap.SuccinctLastPassFlatPair
import all PowerGap.SuccinctLastPassGramDisplacement
import all PowerGap.SuccinctLastPassGramTail
import all PowerGap.SuccinctLastPassGramTarget
import all PowerGap.SuccinctLastPassGramWeight
import all PowerGap.SuccinctLastPassIncidentPurity
import all PowerGap.SuccinctLastPassJoinedWeight
import all PowerGap.SuccinctLastPassKernelBase
import all PowerGap.SuccinctLastPassKernelCost
import all PowerGap.SuccinctLastPassLocalRigidity
import all PowerGap.SuccinctLastPassMaxPower
import all PowerGap.SuccinctLastPassMeetingPairs
import all PowerGap.SuccinctLastPassMixedDiagonal
import all PowerGap.SuccinctLastPassMixedEntry
import all PowerGap.SuccinctLastPassOneRemoval
import all PowerGap.SuccinctLastPassOrbitExclusion
import all PowerGap.SuccinctLastPassOrderInterpolator
import all PowerGap.SuccinctLastPassPairBranch
import all PowerGap.SuccinctLastPassPairSmallCost
import all PowerGap.SuccinctLastPassPairedErrors
import all PowerGap.SuccinctLastPassPartOrbit
import all PowerGap.SuccinctLastPassPhaseCluster
import all PowerGap.SuccinctLastPassPowerFilter
import all PowerGap.SuccinctLastPassPrelude
import all PowerGap.SuccinctLastPassProjectionCapture
import all PowerGap.SuccinctLastPassRayScore
import all PowerGap.SuccinctLastPassRealPhase
import all PowerGap.SuccinctLastPassRecord
import all PowerGap.SuccinctLastPassRectangularFactors
import all PowerGap.SuccinctLastPassRegroupSlot
import all PowerGap.SuccinctLastPassResponse
import all PowerGap.SuccinctLastPassRootAverage
import all PowerGap.SuccinctLastPassRotationMean
import all PowerGap.SuccinctLastPassSampleSelection
import all PowerGap.SuccinctLastPassScaledOverlap
import all PowerGap.SuccinctLastPassScaledRoom
import all PowerGap.SuccinctLastPassScreenTerm
import all PowerGap.SuccinctLastPassSelect
import all PowerGap.SuccinctLastPassShellCost
import all PowerGap.SuccinctLastPassSkewExpect
import all PowerGap.SuccinctLastPassStableSum
import all PowerGap.SuccinctLastPassStop
import all PowerGap.SuccinctLastPassSymmetricDegree
import all PowerGap.SuccinctLastPassTierFit
import all PowerGap.SuccinctLastPassTierSchedule
import all PowerGap.SuccinctLastPassTraceCost
import all PowerGap.SuccinctLastPassTransposeBlocks
import all PowerGap.SuccinctLastPassTripleTerms
import all PowerGap.SuccinctLastPassTurnTolerance
import all PowerGap.SuccinctLastPassTwoAscents
import all PowerGap.SuccinctLastPassWeightedDerivative
import all PowerGap.SuccinctLocalChunkCell
import all PowerGap.SuccinctLocalFitCount
import all PowerGap.SuccinctLocalLadder
import all PowerGap.SuccinctLocalProbes
import all PowerGap.SuccinctLongerAdaptiveWord
import all PowerGap.SuccinctLongerArcStep
import all PowerGap.SuccinctLongerArcWindow
import all PowerGap.SuccinctLongerBalancedAdjoint
import all PowerGap.SuccinctLongerBalancedPieces
import all PowerGap.SuccinctLongerBiasedWord
import all PowerGap.SuccinctLongerCheapScreen
import all PowerGap.SuccinctLongerCircleKernel
import all PowerGap.SuccinctLongerCoreCluster
import all PowerGap.SuccinctLongerDesignAscent
import all PowerGap.SuccinctLongerDiagonalNorm
import all PowerGap.SuccinctLongerDiscAdvance
import all PowerGap.SuccinctLongerDiscOrders
import all PowerGap.SuccinctLongerDiscParseval
import all PowerGap.SuccinctLongerDiscReturnTail
import all PowerGap.SuccinctLongerDiscSlopes
import all PowerGap.SuccinctLongerDisjointProduct
import all PowerGap.SuccinctLongerEnergySpread
import all PowerGap.SuccinctLongerFieldLine
import all PowerGap.SuccinctLongerFieldReflection
import all PowerGap.SuccinctLongerFieldSquareRecord
import all PowerGap.SuccinctLongerFifthRemainder
import all PowerGap.SuccinctLongerFittedScale
import all PowerGap.SuccinctLongerFlatPair
import all PowerGap.SuccinctLongerGramDisplacement
import all PowerGap.SuccinctLongerGramTail
import all PowerGap.SuccinctLongerGramTarget
import all PowerGap.SuccinctLongerGramWeight
import all PowerGap.SuccinctLongerIncidentPurity
import all PowerGap.SuccinctLongerJoinedWeight
import all PowerGap.SuccinctLongerKernelBase
import all PowerGap.SuccinctLongerKernelCost
import all PowerGap.SuccinctLongerLocalRigidity
import all PowerGap.SuccinctLongerMaxPower
import all PowerGap.SuccinctLongerMeetingPairs
import all PowerGap.SuccinctLongerMixedDiagonal
import all PowerGap.SuccinctLongerMixedEntry
import all PowerGap.SuccinctLongerOneRemoval
import all PowerGap.SuccinctLongerOrderInterpolator
import all PowerGap.SuccinctLongerPairBranch
import all PowerGap.SuccinctLongerPairSmallCost
import all PowerGap.SuccinctLongerPairedErrors
import all PowerGap.SuccinctLongerPartOrbit
import all PowerGap.SuccinctLongerPhaseCluster
import all PowerGap.SuccinctLongerPowerFilter
import all PowerGap.SuccinctLongerPrelude
import all PowerGap.SuccinctLongerProjectionCapture
import all PowerGap.SuccinctLongerRayScore
import all PowerGap.SuccinctLongerRealPhase
import all PowerGap.SuccinctLongerRecord
import all PowerGap.SuccinctLongerRectangularFactors
import all PowerGap.SuccinctLongerRegroupSlot
import all PowerGap.SuccinctLongerResponse
import all PowerGap.SuccinctLongerRootAverage
import all PowerGap.SuccinctLongerRotationMean
import all PowerGap.SuccinctLongerSampleSelection
import all PowerGap.SuccinctLongerScaledOverlap
import all PowerGap.SuccinctLongerScaledRoom
import all PowerGap.SuccinctLongerScreenTerm
import all PowerGap.SuccinctLongerSelect
import all PowerGap.SuccinctLongerShellCost
import all PowerGap.SuccinctLongerSkewExpect
import all PowerGap.SuccinctLongerStableSum
import all PowerGap.SuccinctLongerStop
import all PowerGap.SuccinctLongerSymmetricDegree
import all PowerGap.SuccinctLongerTierFit
import all PowerGap.SuccinctLongerTierSchedule
import all PowerGap.SuccinctLongerTraceCost
import all PowerGap.SuccinctLongerTransposeBlocks
import all PowerGap.SuccinctLongerTripleTerms
import all PowerGap.SuccinctLongerTurnTolerance
import all PowerGap.SuccinctLongerTwoAscents
import all PowerGap.SuccinctLongerWeightedDerivative
import all PowerGap.SuccinctLongerWidth
import all PowerGap.SuccinctMatTensor
import all PowerGap.SuccinctMeshReopen
import all PowerGap.SuccinctNearScalar
import all PowerGap.SuccinctOpeningFamily
import all PowerGap.SuccinctOrbitExclusion
import all PowerGap.SuccinctOrderInterpolator
import all PowerGap.SuccinctOutputIntegral
import all PowerGap.SuccinctPaintSum
import all PowerGap.SuccinctPairMass
import all PowerGap.SuccinctPartialMotion
import all PowerGap.SuccinctPartialOverlap
import all PowerGap.SuccinctPhaseAverage
import all PowerGap.SuccinctPlaneCommon
import all PowerGap.SuccinctPowerClipped
import all PowerGap.SuccinctPowerCorrelation
import all PowerGap.SuccinctPowerSieve
import all PowerGap.SuccinctProjectedSkew
import all PowerGap.SuccinctProjectionCapture
import all PowerGap.SuccinctPulseCommutator
import all PowerGap.SuccinctRadialField
import all PowerGap.SuccinctRankBlock
import all PowerGap.SuccinctRankUpgrade
import all PowerGap.SuccinctRawFit
import all PowerGap.SuccinctRayPath
import all PowerGap.SuccinctRayScore
import all PowerGap.SuccinctRemovalBudget
import all PowerGap.SuccinctRowContraction
import all PowerGap.SuccinctScoreCost
import all PowerGap.SuccinctScoreOdds
import all PowerGap.SuccinctScoreRows
import all PowerGap.SuccinctScreenExistence
import all PowerGap.SuccinctScreenRow
import all PowerGap.SuccinctSeparateLists
import all PowerGap.SuccinctShieldedRule
import all PowerGap.SuccinctSignedNoise
import all PowerGap.SuccinctSixthLists
import all PowerGap.SuccinctSixthRemainder
import all PowerGap.SuccinctSixthTerms
import all PowerGap.SuccinctSliceBounds
import all PowerGap.SuccinctSlicePulse
import all PowerGap.SuccinctSliceWord
import all PowerGap.SuccinctSlotTest
import all PowerGap.SuccinctSmallInitial
import all PowerGap.SuccinctSparseProjection
import all PowerGap.SuccinctSpectralMinor
import all PowerGap.SuccinctSphericalCode
import all PowerGap.SuccinctSpreadRise
import all PowerGap.SuccinctSquareCount
import all PowerGap.SuccinctSteadyLedger
import all PowerGap.SuccinctSummandActions
import all PowerGap.SuccinctSummandCore
import all PowerGap.SuccinctSummandWindow
import all PowerGap.SuccinctSymLaw
import all PowerGap.SuccinctSymmetricDegree
import all PowerGap.SuccinctTermCentral
import all PowerGap.SuccinctTermFill
import all PowerGap.SuccinctTermPrice
import all PowerGap.SuccinctTermReject
import all PowerGap.SuccinctThreeSlots
import all PowerGap.SuccinctTierRemoval
import all PowerGap.SuccinctTwiceInserts
import all PowerGap.SuccinctTwoAscents
import all PowerGap.SuccinctWalshFreeze
import all PowerGap.SuccinctWalshTags
import all PowerGap.SuccinctWeakScale
import all PowerGap.SuccinctWordTest
import all PowerGap.SwiftAbelianScale
import all PowerGap.SwiftAdaptiveStop
import all PowerGap.SwiftAnchoredCover
import all PowerGap.SwiftAngleSeparation
import all PowerGap.SwiftArcPath
import all PowerGap.SwiftArcRep
import all PowerGap.SwiftArcWindow
import all PowerGap.SwiftArrayWords
import all PowerGap.SwiftBridgeRamsey
import all PowerGap.SwiftBulkCycle
import all PowerGap.SwiftCappedLoss
import all PowerGap.SwiftCheapScreen
import all PowerGap.SwiftCircleDeficit
import all PowerGap.SwiftConjugateMoments
import all PowerGap.SwiftCoreTrace
import all PowerGap.SwiftCountingBlock
import all PowerGap.SwiftCovariance
import all PowerGap.SwiftDeepAdaptiveWord
import all PowerGap.SwiftDeepArcStep
import all PowerGap.SwiftDeepArcWindow
import all PowerGap.SwiftDeepBalancedAdjoint
import all PowerGap.SwiftDeepBalancedPieces
import all PowerGap.SwiftDeepBiasedWord
import all PowerGap.SwiftDeepCheapScreen
import all PowerGap.SwiftDeepCircleKernel
import all PowerGap.SwiftDeepCoreCluster
import all PowerGap.SwiftDeepDesignAscent
import all PowerGap.SwiftDeepDiagonalNorm
import all PowerGap.SwiftDeepDiscAdvance
import all PowerGap.SwiftDeepDiscOrders
import all PowerGap.SwiftDeepDiscParseval
import all PowerGap.SwiftDeepDiscReturnTail
import all PowerGap.SwiftDeepDiscSlopes
import all PowerGap.SwiftDeepDisjointProduct
import all PowerGap.SwiftDeepEnergySpread
import all PowerGap.SwiftDeepFieldLine
import all PowerGap.SwiftDeepFieldReflection
import all PowerGap.SwiftDeepFieldSquareRecord
import all PowerGap.SwiftDeepFifthRemainder
import all PowerGap.SwiftDeepFittedScale
import all PowerGap.SwiftDeepFlatPair
import all PowerGap.SwiftDeepGramDisplacement
import all PowerGap.SwiftDeepGramTail
import all PowerGap.SwiftDeepGramTarget
import all PowerGap.SwiftDeepGramWeight
import all PowerGap.SwiftDeepIncidentPurity
import all PowerGap.SwiftDeepJoinedWeight
import all PowerGap.SwiftDeepKernelBase
import all PowerGap.SwiftDeepKernelCost
import all PowerGap.SwiftDeepLocalRigidity
import all PowerGap.SwiftDeepMaxPower
import all PowerGap.SwiftDeepMeetingPairs
import all PowerGap.SwiftDeepMixedDiagonal
import all PowerGap.SwiftDeepMixedEntry
import all PowerGap.SwiftDeepOneRemoval
import all PowerGap.SwiftDeepOrbitExclusion
import all PowerGap.SwiftDeepOrderInterpolator
import all PowerGap.SwiftDeepPairBranch
import all PowerGap.SwiftDeepPairSmallCost
import all PowerGap.SwiftDeepPairedErrors
import all PowerGap.SwiftDeepPartOrbit
import all PowerGap.SwiftDeepPhaseCluster
import all PowerGap.SwiftDeepPowerFilter
import all PowerGap.SwiftDeepPrelude
import all PowerGap.SwiftDeepProjectionCapture
import all PowerGap.SwiftDeepRayScore
import all PowerGap.SwiftDeepRealPhase
import all PowerGap.SwiftDeepRecord
import all PowerGap.SwiftDeepRectangularFactors
import all PowerGap.SwiftDeepRegroupSlot
import all PowerGap.SwiftDeepResponse
import all PowerGap.SwiftDeepRootAverage
import all PowerGap.SwiftDeepRotationMean
import all PowerGap.SwiftDeepSampleSelection
import all PowerGap.SwiftDeepScaledOverlap
import all PowerGap.SwiftDeepScaledRoom
import all PowerGap.SwiftDeepScreenTerm
import all PowerGap.SwiftDeepSelect
import all PowerGap.SwiftDeepShellCost
import all PowerGap.SwiftDeepSkewExpect
import all PowerGap.SwiftDeepStableSum
import all PowerGap.SwiftDeepStop
import all PowerGap.SwiftDeepSymmetricDegree
import all PowerGap.SwiftDeepTierFit
import all PowerGap.SwiftDeepTierSchedule
import all PowerGap.SwiftDeepTraceCost
import all PowerGap.SwiftDeepTransposeBlocks
import all PowerGap.SwiftDeepTripleTerms
import all PowerGap.SwiftDeepTurnTolerance
import all PowerGap.SwiftDeepTwoAscents
import all PowerGap.SwiftDeepWeightedDerivative
import all PowerGap.SwiftDiagonalSum
import all PowerGap.SwiftDiscComplex
import all PowerGap.SwiftDiscRegular
import all PowerGap.SwiftDiscReturnStart
import all PowerGap.SwiftDiscShift
import all PowerGap.SwiftFibreScore
import all PowerGap.SwiftFieldColumn
import all PowerGap.SwiftFifthVariance
import all PowerGap.SwiftFirstMoment
import all PowerGap.SwiftGaussianFour
import all PowerGap.SwiftGramBulk
import all PowerGap.SwiftGramCutoff
import all PowerGap.SwiftGramMean
import all PowerGap.SwiftGramOptionTrace
import all PowerGap.SwiftGramTrace
import all PowerGap.SwiftGramVacant
import all PowerGap.SwiftJetRoom
import all PowerGap.SwiftJetSeparation
import all PowerGap.SwiftJoinedRule
import all PowerGap.SwiftJointCluster
import all PowerGap.SwiftKernelFlip
import all PowerGap.SwiftKernelUnion
import all PowerGap.SwiftLocalChunkCell
import all PowerGap.SwiftLocalFitCount
import all PowerGap.SwiftLocalLadder
import all PowerGap.SwiftLocalProbes
import all PowerGap.SwiftLongerAdaptiveWord
import all PowerGap.SwiftLongerArcStep
import all PowerGap.SwiftLongerArcWindow
import all PowerGap.SwiftLongerBalancedAdjoint
import all PowerGap.SwiftLongerBalancedPieces
import all PowerGap.SwiftLongerBiasedWord
import all PowerGap.SwiftLongerCheapScreen
import all PowerGap.SwiftLongerCircleKernel
import all PowerGap.SwiftLongerCoreCluster
import all PowerGap.SwiftLongerDesignAscent
import all PowerGap.SwiftLongerDiagonalNorm
import all PowerGap.SwiftLongerDiscAdvance
import all PowerGap.SwiftLongerDiscOrders
import all PowerGap.SwiftLongerDiscParseval
import all PowerGap.SwiftLongerDiscReturnTail
import all PowerGap.SwiftLongerDiscSlopes
import all PowerGap.SwiftLongerDisjointProduct
import all PowerGap.SwiftLongerEnergySpread
import all PowerGap.SwiftLongerFieldLine
import all PowerGap.SwiftLongerFieldReflection
import all PowerGap.SwiftLongerFieldSquareRecord
import all PowerGap.SwiftLongerFifthRemainder
import all PowerGap.SwiftLongerFittedScale
import all PowerGap.SwiftLongerFlatPair
import all PowerGap.SwiftLongerGramDisplacement
import all PowerGap.SwiftLongerGramTail
import all PowerGap.SwiftLongerGramTarget
import all PowerGap.SwiftLongerGramWeight
import all PowerGap.SwiftLongerIncidentPurity
import all PowerGap.SwiftLongerJoinedWeight
import all PowerGap.SwiftLongerKernelBase
import all PowerGap.SwiftLongerKernelCost
import all PowerGap.SwiftLongerLocalRigidity
import all PowerGap.SwiftLongerMaxPower
import all PowerGap.SwiftLongerMeetingPairs
import all PowerGap.SwiftLongerMixedDiagonal
import all PowerGap.SwiftLongerMixedEntry
import all PowerGap.SwiftLongerOneRemoval
import all PowerGap.SwiftLongerOrderInterpolator
import all PowerGap.SwiftLongerPairBranch
import all PowerGap.SwiftLongerPairSmallCost
import all PowerGap.SwiftLongerPairedErrors
import all PowerGap.SwiftLongerPartOrbit
import all PowerGap.SwiftLongerPhaseCluster
import all PowerGap.SwiftLongerPowerFilter
import all PowerGap.SwiftLongerPrelude
import all PowerGap.SwiftLongerProjectionCapture
import all PowerGap.SwiftLongerRayScore
import all PowerGap.SwiftLongerRealPhase
import all PowerGap.SwiftLongerRecord
import all PowerGap.SwiftLongerRectangularFactors
import all PowerGap.SwiftLongerRegroupSlot
import all PowerGap.SwiftLongerResponse
import all PowerGap.SwiftLongerRootAverage
import all PowerGap.SwiftLongerRotationMean
import all PowerGap.SwiftLongerSampleSelection
import all PowerGap.SwiftLongerScaledOverlap
import all PowerGap.SwiftLongerScaledRoom
import all PowerGap.SwiftLongerScreenTerm
import all PowerGap.SwiftLongerSelect
import all PowerGap.SwiftLongerShellCost
import all PowerGap.SwiftLongerSkewExpect
import all PowerGap.SwiftLongerStableSum
import all PowerGap.SwiftLongerStop
import all PowerGap.SwiftLongerSymmetricDegree
import all PowerGap.SwiftLongerTierFit
import all PowerGap.SwiftLongerTierSchedule
import all PowerGap.SwiftLongerTraceCost
import all PowerGap.SwiftLongerTransposeBlocks
import all PowerGap.SwiftLongerTripleTerms
import all PowerGap.SwiftLongerTurnTolerance
import all PowerGap.SwiftLongerTwoAscents
import all PowerGap.SwiftLongerWeightedDerivative
import all PowerGap.SwiftLongerWidth
import all PowerGap.SwiftMatTensor
import all PowerGap.SwiftNearScalar
import all PowerGap.SwiftOpeningWindow
import all PowerGap.SwiftOrbitExclusion
import all PowerGap.SwiftOrderInterpolator
import all PowerGap.SwiftOutputIntegral
import all PowerGap.SwiftPaintSum
import all PowerGap.SwiftPairMass
import all PowerGap.SwiftPartialMotion
import all PowerGap.SwiftPartialOverlap
import all PowerGap.SwiftPhaseAverage
import all PowerGap.SwiftPlaneCommon
import all PowerGap.SwiftPowerSieve
import all PowerGap.SwiftProjectedSkew
import all PowerGap.SwiftProjectionCapture
import all PowerGap.SwiftPulseCommutator
import all PowerGap.SwiftRadialField
import all PowerGap.SwiftRankBlock
import all PowerGap.SwiftRankUpgrade
import all PowerGap.SwiftRawFit
import all PowerGap.SwiftRayScore
import all PowerGap.SwiftRemovalBudget
import all PowerGap.SwiftRootFactors
import all PowerGap.SwiftRowContraction
import all PowerGap.SwiftScoreCost
import all PowerGap.SwiftScoreOdds
import all PowerGap.SwiftScoreRows
import all PowerGap.SwiftScreenRow
import all PowerGap.SwiftSeparateLists
import all PowerGap.SwiftShieldedRule
import all PowerGap.SwiftSignedNoise
import all PowerGap.SwiftSixthLists
import all PowerGap.SwiftSixthRemainder
import all PowerGap.SwiftSixthTerms
import all PowerGap.SwiftSliceAlign
import all PowerGap.SwiftSliceComplex
import all PowerGap.SwiftSliceFourth
import all PowerGap.SwiftSlotTest
import all PowerGap.SwiftSmallInitial
import all PowerGap.SwiftSparseProjection
import all PowerGap.SwiftSpectralMinor
import all PowerGap.SwiftSphericalCode
import all PowerGap.SwiftSpreadRise
import all PowerGap.SwiftSquareCount
import all PowerGap.SwiftSteadyLedger
import all PowerGap.SwiftSummandActions
import all PowerGap.SwiftSummandPopulation
import all PowerGap.SwiftSummandTotal
import all PowerGap.SwiftSymLaw
import all PowerGap.SwiftSymmetricDegree
import all PowerGap.SwiftTermBoth
import all PowerGap.SwiftTermClock
import all PowerGap.SwiftTermEnd
import all PowerGap.SwiftTermPrice
import all PowerGap.SwiftThreeSlots
import all PowerGap.SwiftTierRemoval
import all PowerGap.SwiftTwiceInserts
import all PowerGap.SwiftTwoAscents
import all PowerGap.SwiftWalshFreeze
import all PowerGap.SwiftWalshTags
import all PowerGap.SwiftWeakScale
import all PowerGap.SwiftWindowPayments
import all PowerGap.SwiftWordTest
import all PowerGap.ThinAbelianScale
import all PowerGap.ThinAdaptiveStop
import all PowerGap.ThinAnchoredCover
import all PowerGap.ThinAngleSeparation
import all PowerGap.ThinArcPath
import all PowerGap.ThinArcRep
import all PowerGap.ThinArcWindow
import all PowerGap.ThinArrayWords
import all PowerGap.ThinBridgeRamsey
import all PowerGap.ThinBulkCycle
import all PowerGap.ThinCappedLoss
import all PowerGap.ThinCircleDeficit
import all PowerGap.ThinConjugateMoments
import all PowerGap.ThinCoreCover
import all PowerGap.ThinCoreTrace
import all PowerGap.ThinCountingBlock
import all PowerGap.ThinCovariance
import all PowerGap.ThinCutSets
import all PowerGap.ThinDiagonalSum
import all PowerGap.ThinDiscComplex
import all PowerGap.ThinDiscRegular
import all PowerGap.ThinDiscReturnStart
import all PowerGap.ThinDiscShift
import all PowerGap.ThinEndWeight
import all PowerGap.ThinFibreScore
import all PowerGap.ThinFieldColumn
import all PowerGap.ThinFirstMoment
import all PowerGap.ThinFixedRange
import all PowerGap.ThinFourCap
import all PowerGap.ThinGaussianFour
import all PowerGap.ThinGcdCost
import all PowerGap.ThinGramBulk
import all PowerGap.ThinGramCutoff
import all PowerGap.ThinGramOptionTrace
import all PowerGap.ThinGramTrace
import all PowerGap.ThinGramVacant
import all PowerGap.ThinJetRoom
import all PowerGap.ThinJetSeparation
import all PowerGap.ThinJoinedRule
import all PowerGap.ThinJointCluster
import all PowerGap.ThinKernelFlip
import all PowerGap.ThinKernelUnion
import all PowerGap.ThinLocalChunkCell
import all PowerGap.ThinLocalFitCount
import all PowerGap.ThinLocalLadder
import all PowerGap.ThinLocalProbes
import all PowerGap.ThinLongerAdaptiveWord
import all PowerGap.ThinLongerArcStep
import all PowerGap.ThinLongerArcWindow
import all PowerGap.ThinLongerBalancedAdjoint
import all PowerGap.ThinLongerBalancedPieces
import all PowerGap.ThinLongerBiasedWord
import all PowerGap.ThinLongerCheapScreen
import all PowerGap.ThinLongerCircleKernel
import all PowerGap.ThinLongerCoreCluster
import all PowerGap.ThinLongerDesignAscent
import all PowerGap.ThinLongerDiagonalNorm
import all PowerGap.ThinLongerDiscAdvance
import all PowerGap.ThinLongerDiscOrders
import all PowerGap.ThinLongerDiscParseval
import all PowerGap.ThinLongerDiscReturnTail
import all PowerGap.ThinLongerDiscSlopes
import all PowerGap.ThinLongerDisjointProduct
import all PowerGap.ThinLongerEnergySpread
import all PowerGap.ThinLongerFieldLine
import all PowerGap.ThinLongerFieldReflection
import all PowerGap.ThinLongerFieldSquareRecord
import all PowerGap.ThinLongerFifthRemainder
import all PowerGap.ThinLongerFittedScale
import all PowerGap.ThinLongerFlatPair
import all PowerGap.ThinLongerGramDisplacement
import all PowerGap.ThinLongerGramTail
import all PowerGap.ThinLongerGramTarget
import all PowerGap.ThinLongerGramWeight
import all PowerGap.ThinLongerIncidentPurity
import all PowerGap.ThinLongerJoinedWeight
import all PowerGap.ThinLongerKernelBase
import all PowerGap.ThinLongerKernelCost
import all PowerGap.ThinLongerLocalRigidity
import all PowerGap.ThinLongerMaxPower
import all PowerGap.ThinLongerMeetingPairs
import all PowerGap.ThinLongerMixedDiagonal
import all PowerGap.ThinLongerMixedEntry
import all PowerGap.ThinLongerOneRemoval
import all PowerGap.ThinLongerOrbitExclusion
import all PowerGap.ThinLongerOrderInterpolator
import all PowerGap.ThinLongerPairBranch
import all PowerGap.ThinLongerPairSmallCost
import all PowerGap.ThinLongerPairedErrors
import all PowerGap.ThinLongerPartOrbit
import all PowerGap.ThinLongerPhaseCluster
import all PowerGap.ThinLongerPowerFilter
import all PowerGap.ThinLongerPrelude
import all PowerGap.ThinLongerProjectionCapture
import all PowerGap.ThinLongerRayScore
import all PowerGap.ThinLongerRealPhase
import all PowerGap.ThinLongerRecord
import all PowerGap.ThinLongerRectangularFactors
import all PowerGap.ThinLongerRegroupSlot
import all PowerGap.ThinLongerResponse
import all PowerGap.ThinLongerRootAverage
import all PowerGap.ThinLongerRotationMean
import all PowerGap.ThinLongerSampleSelection
import all PowerGap.ThinLongerScaledOverlap
import all PowerGap.ThinLongerScaledRoom
import all PowerGap.ThinLongerScreenTerm
import all PowerGap.ThinLongerSelect
import all PowerGap.ThinLongerShellCost
import all PowerGap.ThinLongerSkewExpect
import all PowerGap.ThinLongerStableSum
import all PowerGap.ThinLongerStop
import all PowerGap.ThinLongerSymmetricDegree
import all PowerGap.ThinLongerTierFit
import all PowerGap.ThinLongerTierSchedule
import all PowerGap.ThinLongerTraceCost
import all PowerGap.ThinLongerTransposeBlocks
import all PowerGap.ThinLongerTripleTerms
import all PowerGap.ThinLongerTurnTolerance
import all PowerGap.ThinLongerTwoAscents
import all PowerGap.ThinLongerWeightedDerivative
import all PowerGap.ThinLongerWidth
import all PowerGap.ThinMatFrame
import all PowerGap.ThinNearScalar
import all PowerGap.ThinOrbitExclusion
import all PowerGap.ThinOrbitRestart
import all PowerGap.ThinOrderInterpolator
import all PowerGap.ThinOutputIntegral
import all PowerGap.ThinPaddedEnergy
import all PowerGap.ThinPaintEnergy
import all PowerGap.ThinPairMass
import all PowerGap.ThinPartialMotion
import all PowerGap.ThinPhaseAverage
import all PowerGap.ThinPilotAdaptiveWord
import all PowerGap.ThinPilotArcStep
import all PowerGap.ThinPilotArcWindow
import all PowerGap.ThinPilotBalancedAdjoint
import all PowerGap.ThinPilotBalancedPieces
import all PowerGap.ThinPilotBiasedWord
import all PowerGap.ThinPilotCheapScreen
import all PowerGap.ThinPilotCircleKernel
import all PowerGap.ThinPilotCoreCluster
import all PowerGap.ThinPilotDesignAscent
import all PowerGap.ThinPilotDiagonalNorm
import all PowerGap.ThinPilotDiscAdvance
import all PowerGap.ThinPilotDiscOrders
import all PowerGap.ThinPilotDiscParseval
import all PowerGap.ThinPilotDiscReturnTail
import all PowerGap.ThinPilotDiscSlopes
import all PowerGap.ThinPilotDisjointProduct
import all PowerGap.ThinPilotEnergySpread
import all PowerGap.ThinPilotFieldLine
import all PowerGap.ThinPilotFieldReflection
import all PowerGap.ThinPilotFieldSquareRecord
import all PowerGap.ThinPilotFifthRemainder
import all PowerGap.ThinPilotFittedScale
import all PowerGap.ThinPilotFlatPair
import all PowerGap.ThinPilotGramDisplacement
import all PowerGap.ThinPilotGramTail
import all PowerGap.ThinPilotGramTarget
import all PowerGap.ThinPilotGramWeight
import all PowerGap.ThinPilotIncidentPurity
import all PowerGap.ThinPilotJoinedWeight
import all PowerGap.ThinPilotKernelBase
import all PowerGap.ThinPilotKernelCost
import all PowerGap.ThinPilotLocalRigidity
import all PowerGap.ThinPilotMaxPower
import all PowerGap.ThinPilotMeetingPairs
import all PowerGap.ThinPilotMixedDiagonal
import all PowerGap.ThinPilotMixedEntry
import all PowerGap.ThinPilotOneRemoval
import all PowerGap.ThinPilotOrderInterpolator
import all PowerGap.ThinPilotPairBranch
import all PowerGap.ThinPilotPairSmallCost
import all PowerGap.ThinPilotPairedErrors
import all PowerGap.ThinPilotPartOrbit
import all PowerGap.ThinPilotPhaseCluster
import all PowerGap.ThinPilotPowerFilter
import all PowerGap.ThinPilotProjectionCapture
import all PowerGap.ThinPilotRayScore
import all PowerGap.ThinPilotRealPhase
import all PowerGap.ThinPilotRecord
import all PowerGap.ThinPilotRectangularFactors
import all PowerGap.ThinPilotRegroupSlot
import all PowerGap.ThinPilotResponse
import all PowerGap.ThinPilotRootAverage
import all PowerGap.ThinPilotRotationMean
import all PowerGap.ThinPilotSampleSelection
import all PowerGap.ThinPilotScaledOverlap
import all PowerGap.ThinPilotScaledRoom
import all PowerGap.ThinPilotScreenTerm
import all PowerGap.ThinPilotShellCost
import all PowerGap.ThinPilotSkewExpect
import all PowerGap.ThinPilotStableSum
import all PowerGap.ThinPilotSymmetricDegree
import all PowerGap.ThinPilotTierFit
import all PowerGap.ThinPilotTierSchedule
import all PowerGap.ThinPilotTraceCost
import all PowerGap.ThinPilotTransposeBlocks
import all PowerGap.ThinPilotTripleTerms
import all PowerGap.ThinPilotTurnTolerance
import all PowerGap.ThinPilotTwoAscents
import all PowerGap.ThinPilotWeightedDerivative
import all PowerGap.ThinPlaneCommon
import all PowerGap.ThinPowerSieve
import all PowerGap.ThinProjectedSkew
import all PowerGap.ThinProjectionCapture
import all PowerGap.ThinPulseCommutator
import all PowerGap.ThinQuadMean
import all PowerGap.ThinRadialField
import all PowerGap.ThinRankBlock
import all PowerGap.ThinRankUpgrade
import all PowerGap.ThinRawFit
import all PowerGap.ThinRayScore
import all PowerGap.ThinRemovalBudget
import all PowerGap.ThinRootBand
import all PowerGap.ThinSampleCost
import all PowerGap.ThinScoreCost
import all PowerGap.ThinScoreOdds
import all PowerGap.ThinScoreRows
import all PowerGap.ThinScreenRow
import all PowerGap.ThinShieldedRule
import all PowerGap.ThinSignedNoise
import all PowerGap.ThinSliceConflict
import all PowerGap.ThinSliceOrbit
import all PowerGap.ThinSliceProjection
import all PowerGap.ThinSlotPairs
import all PowerGap.ThinSlotQuadruples
import all PowerGap.ThinSlotTest
import all PowerGap.ThinSmallInitial
import all PowerGap.ThinSparseProduct
import all PowerGap.ThinSparseProjection
import all PowerGap.ThinSpectralMinor
import all PowerGap.ThinSphericalCode
import all PowerGap.ThinSpreadRise
import all PowerGap.ThinSquareCount
import all PowerGap.ThinSteadyLedger
import all PowerGap.ThinSummandActions
import all PowerGap.ThinSummandEstimates
import all PowerGap.ThinSymLaw
import all PowerGap.ThinSymmetricDegree
import all PowerGap.ThinTermFinish
import all PowerGap.ThinTermLabels
import all PowerGap.ThinTermPrice
import all PowerGap.ThinTermPriceAll
import all PowerGap.ThinTierRemoval
import all PowerGap.ThinTwiceInserts
import all PowerGap.ThinTwoAscents
import all PowerGap.ThinWalshFreeze
import all PowerGap.ThinWalshTags
import all PowerGap.ThinWeakScale
import all PowerGap.ThinWordTest
import all PowerGap.TightEndAbelianScale
import all PowerGap.TightEndAnchoredCover
import all PowerGap.TightEndAngleSeparation
import all PowerGap.TightEndArcRep
import all PowerGap.TightEndArrayWords
import all PowerGap.TightEndBridgeStart
import all PowerGap.TightEndBulkCycle
import all PowerGap.TightEndCappedLoss
import all PowerGap.TightEndCircleDeficit
import all PowerGap.TightEndConjugateMoments
import all PowerGap.TightEndCoreTrace
import all PowerGap.TightEndCountingBlock
import all PowerGap.TightEndCovariance
import all PowerGap.TightEndDeepAdaptiveWord
import all PowerGap.TightEndDeepArcStep
import all PowerGap.TightEndDeepArcWindow
import all PowerGap.TightEndDeepBalancedAdjoint
import all PowerGap.TightEndDeepBalancedPieces
import all PowerGap.TightEndDeepBiasedWord
import all PowerGap.TightEndDeepCheapScreen
import all PowerGap.TightEndDeepCircleKernel
import all PowerGap.TightEndDeepCoreCluster
import all PowerGap.TightEndDeepDesignAscent
import all PowerGap.TightEndDeepDiagonalNorm
import all PowerGap.TightEndDeepDiscAdvance
import all PowerGap.TightEndDeepDiscOrders
import all PowerGap.TightEndDeepDiscParseval
import all PowerGap.TightEndDeepDiscReturnTail
import all PowerGap.TightEndDeepDiscSlopes
import all PowerGap.TightEndDeepDisjointProduct
import all PowerGap.TightEndDeepEnergySpread
import all PowerGap.TightEndDeepFieldLine
import all PowerGap.TightEndDeepFieldReflection
import all PowerGap.TightEndDeepFieldSquareRecord
import all PowerGap.TightEndDeepFifthRemainder
import all PowerGap.TightEndDeepFittedScale
import all PowerGap.TightEndDeepFlatPair
import all PowerGap.TightEndDeepGramDisplacement
import all PowerGap.TightEndDeepGramTail
import all PowerGap.TightEndDeepGramTarget
import all PowerGap.TightEndDeepGramWeight
import all PowerGap.TightEndDeepIncidentPurity
import all PowerGap.TightEndDeepJoinedWeight
import all PowerGap.TightEndDeepKernelBase
import all PowerGap.TightEndDeepKernelCost
import all PowerGap.TightEndDeepLocalRigidity
import all PowerGap.TightEndDeepMaxPower
import all PowerGap.TightEndDeepMeetingPairs
import all PowerGap.TightEndDeepMixedDiagonal
import all PowerGap.TightEndDeepMixedEntry
import all PowerGap.TightEndDeepOneRemoval
import all PowerGap.TightEndDeepOrbitExclusion
import all PowerGap.TightEndDeepOrderInterpolator
import all PowerGap.TightEndDeepPairBranch
import all PowerGap.TightEndDeepPairSmallCost
import all PowerGap.TightEndDeepPairedErrors
import all PowerGap.TightEndDeepPartOrbit
import all PowerGap.TightEndDeepPhaseCluster
import all PowerGap.TightEndDeepPowerFilter
import all PowerGap.TightEndDeepPrelude
import all PowerGap.TightEndDeepProjectionCapture
import all PowerGap.TightEndDeepRayScore
import all PowerGap.TightEndDeepRealPhase
import all PowerGap.TightEndDeepRecord
import all PowerGap.TightEndDeepRectangularFactors
import all PowerGap.TightEndDeepRegroupSlot
import all PowerGap.TightEndDeepResponse
import all PowerGap.TightEndDeepRootAverage
import all PowerGap.TightEndDeepRotationMean
import all PowerGap.TightEndDeepSampleSelection
import all PowerGap.TightEndDeepScaledOverlap
import all PowerGap.TightEndDeepScaledRoom
import all PowerGap.TightEndDeepScreenTerm
import all PowerGap.TightEndDeepSelect
import all PowerGap.TightEndDeepShellCost
import all PowerGap.TightEndDeepSkewExpect
import all PowerGap.TightEndDeepStableSum
import all PowerGap.TightEndDeepStop
import all PowerGap.TightEndDeepSymmetricDegree
import all PowerGap.TightEndDeepTierFit
import all PowerGap.TightEndDeepTierSchedule
import all PowerGap.TightEndDeepTraceCost
import all PowerGap.TightEndDeepTransposeBlocks
import all PowerGap.TightEndDeepTripleTerms
import all PowerGap.TightEndDeepTurnTolerance
import all PowerGap.TightEndDeepTwoAscents
import all PowerGap.TightEndDeepWeightedDerivative
import all PowerGap.TightEndDiagonalSum
import all PowerGap.TightEndDiscComplex
import all PowerGap.TightEndDiscRegular
import all PowerGap.TightEndDiscReturnStart
import all PowerGap.TightEndDiscShift
import all PowerGap.TightEndFibreScore
import all PowerGap.TightEndFieldColumn
import all PowerGap.TightEndFifthVariance
import all PowerGap.TightEndFirstMoment
import all PowerGap.TightEndFourthTrace
import all PowerGap.TightEndGapConflict
import all PowerGap.TightEndGapImages
import all PowerGap.TightEndGaussianFour
import all PowerGap.TightEndGramBulk
import all PowerGap.TightEndGramCutoff
import all PowerGap.TightEndGramMean
import all PowerGap.TightEndGramOptionTrace
import all PowerGap.TightEndGramTrace
import all PowerGap.TightEndGramVacant
import all PowerGap.TightEndJetRoom
import all PowerGap.TightEndJetSeparation
import all PowerGap.TightEndJoinedRule
import all PowerGap.TightEndJointCluster
import all PowerGap.TightEndKernelFlip
import all PowerGap.TightEndKernelLoss
import all PowerGap.TightEndKernelUnion
import all PowerGap.TightEndLastPassAdaptiveWord
import all PowerGap.TightEndLastPassArcStep
import all PowerGap.TightEndLastPassArcWindow
import all PowerGap.TightEndLastPassBalancedAdjoint
import all PowerGap.TightEndLastPassBalancedPieces
import all PowerGap.TightEndLastPassBiasedWord
import all PowerGap.TightEndLastPassCheapScreen
import all PowerGap.TightEndLastPassCircleKernel
import all PowerGap.TightEndLastPassCoreCluster
import all PowerGap.TightEndLastPassDesignAscent
import all PowerGap.TightEndLastPassDiagonalNorm
import all PowerGap.TightEndLastPassDiscAdvance
import all PowerGap.TightEndLastPassDiscOrders
import all PowerGap.TightEndLastPassDiscParseval
import all PowerGap.TightEndLastPassDiscReturnTail
import all PowerGap.TightEndLastPassDiscSlopes
import all PowerGap.TightEndLastPassDisjointProduct
import all PowerGap.TightEndLastPassEnergySpread
import all PowerGap.TightEndLastPassFieldLine
import all PowerGap.TightEndLastPassFieldReflection
import all PowerGap.TightEndLastPassFieldSquareRecord
import all PowerGap.TightEndLastPassFifthRemainder
import all PowerGap.TightEndLastPassFittedScale
import all PowerGap.TightEndLastPassFlatPair
import all PowerGap.TightEndLastPassGramDisplacement
import all PowerGap.TightEndLastPassGramTail
import all PowerGap.TightEndLastPassGramTarget
import all PowerGap.TightEndLastPassGramWeight
import all PowerGap.TightEndLastPassIncidentPurity
import all PowerGap.TightEndLastPassJoinedWeight
import all PowerGap.TightEndLastPassKernelBase
import all PowerGap.TightEndLastPassKernelCost
import all PowerGap.TightEndLastPassLocalRigidity
import all PowerGap.TightEndLastPassMaxPower
import all PowerGap.TightEndLastPassMeetingPairs
import all PowerGap.TightEndLastPassMixedDiagonal
import all PowerGap.TightEndLastPassMixedEntry
import all PowerGap.TightEndLastPassOneRemoval
import all PowerGap.TightEndLastPassOrbitExclusion
import all PowerGap.TightEndLastPassOrderInterpolator
import all PowerGap.TightEndLastPassPairBranch
import all PowerGap.TightEndLastPassPairSmallCost
import all PowerGap.TightEndLastPassPairedErrors
import all PowerGap.TightEndLastPassPartOrbit
import all PowerGap.TightEndLastPassPhaseCluster
import all PowerGap.TightEndLastPassPowerFilter
import all PowerGap.TightEndLastPassPrelude
import all PowerGap.TightEndLastPassProjectionCapture
import all PowerGap.TightEndLastPassRayScore
import all PowerGap.TightEndLastPassRealPhase
import all PowerGap.TightEndLastPassRecord
import all PowerGap.TightEndLastPassRectangularFactors
import all PowerGap.TightEndLastPassRegroupSlot
import all PowerGap.TightEndLastPassResponse
import all PowerGap.TightEndLastPassRootAverage
import all PowerGap.TightEndLastPassRotationMean
import all PowerGap.TightEndLastPassSampleSelection
import all PowerGap.TightEndLastPassScaledOverlap
import all PowerGap.TightEndLastPassScaledRoom
import all PowerGap.TightEndLastPassScreenTerm
import all PowerGap.TightEndLastPassSelect
import all PowerGap.TightEndLastPassShellCost
import all PowerGap.TightEndLastPassSkewExpect
import all PowerGap.TightEndLastPassStableSum
import all PowerGap.TightEndLastPassStop
import all PowerGap.TightEndLastPassSymmetricDegree
import all PowerGap.TightEndLastPassTierFit
import all PowerGap.TightEndLastPassTierSchedule
import all PowerGap.TightEndLastPassTraceCost
import all PowerGap.TightEndLastPassTransposeBlocks
import all PowerGap.TightEndLastPassTripleTerms
import all PowerGap.TightEndLastPassTurnTolerance
import all PowerGap.TightEndLastPassTwoAscents
import all PowerGap.TightEndLastPassWeightedDerivative
import all PowerGap.TightEndLineFit
import all PowerGap.TightEndLocalChunkCell
import all PowerGap.TightEndLocalFitCount
import all PowerGap.TightEndLocalLadder
import all PowerGap.TightEndLocalProbes
import all PowerGap.TightEndLongerAdaptiveWord
import all PowerGap.TightEndLongerArcStep
import all PowerGap.TightEndLongerArcWindow
import all PowerGap.TightEndLongerBalancedAdjoint
import all PowerGap.TightEndLongerBalancedPieces
import all PowerGap.TightEndLongerBiasedWord
import all PowerGap.TightEndLongerCheapScreen
import all PowerGap.TightEndLongerCircleKernel
import all PowerGap.TightEndLongerCoreCluster
import all PowerGap.TightEndLongerDesignAscent
import all PowerGap.TightEndLongerDiagonalNorm
import all PowerGap.TightEndLongerDiscAdvance
import all PowerGap.TightEndLongerDiscOrders
import all PowerGap.TightEndLongerDiscParseval
import all PowerGap.TightEndLongerDiscReturnTail
import all PowerGap.TightEndLongerDiscSlopes
import all PowerGap.TightEndLongerDisjointProduct
import all PowerGap.TightEndLongerEnergySpread
import all PowerGap.TightEndLongerFieldLine
import all PowerGap.TightEndLongerFieldReflection
import all PowerGap.TightEndLongerFieldSquareRecord
import all PowerGap.TightEndLongerFifthRemainder
import all PowerGap.TightEndLongerFittedScale
import all PowerGap.TightEndLongerFlatPair
import all PowerGap.TightEndLongerGramDisplacement
import all PowerGap.TightEndLongerGramTail
import all PowerGap.TightEndLongerGramTarget
import all PowerGap.TightEndLongerGramWeight
import all PowerGap.TightEndLongerIncidentPurity
import all PowerGap.TightEndLongerJoinedWeight
import all PowerGap.TightEndLongerKernelBase
import all PowerGap.TightEndLongerKernelCost
import all PowerGap.TightEndLongerLocalRigidity
import all PowerGap.TightEndLongerMaxPower
import all PowerGap.TightEndLongerMeetingPairs
import all PowerGap.TightEndLongerMixedDiagonal
import all PowerGap.TightEndLongerMixedEntry
import all PowerGap.TightEndLongerOneRemoval
import all PowerGap.TightEndLongerOrderInterpolator
import all PowerGap.TightEndLongerPairBranch
import all PowerGap.TightEndLongerPairSmallCost
import all PowerGap.TightEndLongerPairedErrors
import all PowerGap.TightEndLongerPartOrbit
import all PowerGap.TightEndLongerPhaseCluster
import all PowerGap.TightEndLongerPowerFilter
import all PowerGap.TightEndLongerPrelude
import all PowerGap.TightEndLongerProjectionCapture
import all PowerGap.TightEndLongerRayScore
import all PowerGap.TightEndLongerRealPhase
import all PowerGap.TightEndLongerRecord
import all PowerGap.TightEndLongerRectangularFactors
import all PowerGap.TightEndLongerRegroupSlot
import all PowerGap.TightEndLongerResponse
import all PowerGap.TightEndLongerRootAverage
import all PowerGap.TightEndLongerRotationMean
import all PowerGap.TightEndLongerSampleSelection
import all PowerGap.TightEndLongerScaledOverlap
import all PowerGap.TightEndLongerScaledRoom
import all PowerGap.TightEndLongerScreenTerm
import all PowerGap.TightEndLongerSelect
import all PowerGap.TightEndLongerShellCost
import all PowerGap.TightEndLongerSkewExpect
import all PowerGap.TightEndLongerStableSum
import all PowerGap.TightEndLongerStop
import all PowerGap.TightEndLongerSymmetricDegree
import all PowerGap.TightEndLongerTierFit
import all PowerGap.TightEndLongerTierSchedule
import all PowerGap.TightEndLongerTraceCost
import all PowerGap.TightEndLongerTransposeBlocks
import all PowerGap.TightEndLongerTripleTerms
import all PowerGap.TightEndLongerTurnTolerance
import all PowerGap.TightEndLongerTwoAscents
import all PowerGap.TightEndLongerWeightedDerivative
import all PowerGap.TightEndLongerWidth
import all PowerGap.TightEndMatTensor
import all PowerGap.TightEndNearScalar
import all PowerGap.TightEndOpeningOrbit
import all PowerGap.TightEndOrbitExclusion
import all PowerGap.TightEndOrderInterpolator
import all PowerGap.TightEndOutputIntegral
import all PowerGap.TightEndPaintSum
import all PowerGap.TightEndPairMass
import all PowerGap.TightEndPartialMotion
import all PowerGap.TightEndPartialOverlap
import all PowerGap.TightEndPhaseAverage
import all PowerGap.TightEndPlaneCommon
import all PowerGap.TightEndPowerSieve
import all PowerGap.TightEndProjectedSkew
import all PowerGap.TightEndProjectionCapture
import all PowerGap.TightEndPulseCommutator
import all PowerGap.TightEndRadialField
import all PowerGap.TightEndRankBlock
import all PowerGap.TightEndRankUpgrade
import all PowerGap.TightEndRawFit
import all PowerGap.TightEndRayScore
import all PowerGap.TightEndRemovalBudget
import all PowerGap.TightEndRowContraction
import all PowerGap.TightEndScoreCost
import all PowerGap.TightEndScoreOdds
import all PowerGap.TightEndScoreRoom
import all PowerGap.TightEndScoreRows
import all PowerGap.TightEndScreenRank
import all PowerGap.TightEndScreenRow
import all PowerGap.TightEndSecondAscent
import all PowerGap.TightEndSeparateLists
import all PowerGap.TightEndShieldedRule
import all PowerGap.TightEndSignedNoise
import all PowerGap.TightEndSixthLists
import all PowerGap.TightEndSixthRemainder
import all PowerGap.TightEndSixthTerms
import all PowerGap.TightEndSliceEntries
import all PowerGap.TightEndSliceSlots
import all PowerGap.TightEndSlotTest
import all PowerGap.TightEndSmallInitial
import all PowerGap.TightEndSparseProjection
import all PowerGap.TightEndSpectralMinor
import all PowerGap.TightEndSphericalCode
import all PowerGap.TightEndSpreadRise
import all PowerGap.TightEndSquareCount
import all PowerGap.TightEndSteadyLedger
import all PowerGap.TightEndSummandActions
import all PowerGap.TightEndSummandNoStart
import all PowerGap.TightEndSymLaw
import all PowerGap.TightEndSymmetricDegree
import all PowerGap.TightEndTermAllClose
import all PowerGap.TightEndTermCount
import all PowerGap.TightEndTermFees
import all PowerGap.TightEndTermPrice
import all PowerGap.TightEndTermRadius
import all PowerGap.TightEndThreeSlots
import all PowerGap.TightEndTierRemoval
import all PowerGap.TightEndTwiceInserts
import all PowerGap.TightEndTwoAscents
import all PowerGap.TightEndWalshFreeze
import all PowerGap.TightEndWalshTags
import all PowerGap.TightEndWeakScale
import all PowerGap.TightEndWordTest
import all PowerGap.DensityArc
import all PowerGap.DensityJump
import all PowerGap.FrontSquare
import all PowerGap.FrontReps
import all PowerGap.FrontFourth
import all PowerGap.FrontJoint
import all PowerGap.FrontFine
import all PowerGap.FrontLift
import all PowerGap.FrontCompress
import all PowerGap.FrontCheap
import all PowerGap.FrontComplement
import all PowerGap.FrontRebased
import all PowerGap.FrontReplace
import all PowerGap.FrontBudget
import all PowerGap.FrontEconomy
import all PowerGap.FrontRequest
import all PowerGap.FrontExponents
import all PowerGap.FrontReduced
import all PowerGap.FrontOpening
import all PowerGap.FrontPair
import all PowerGap.FrontPairDist
import all PowerGap.FrontModel
import all PowerGap.FrontCombine
import all PowerGap.FrontGluing
import all PowerGap.FrontLeaves
import all PowerGap.FrontFees
import all PowerGap.FrontMerge
import all PowerGap.FrontActions
import all PowerGap.FrontResists
import all PowerGap.FrontBoth
import all PowerGap.FrontCascade
import all PowerGap.FrontRoot
import all PowerGap.FrontNarrow
import all PowerGap.FrontNear
import all PowerGap.FrontRelative
import all PowerGap.FrontDetection
import all PowerGap.FrontSummands
import all PowerGap.FrontGrid
import all PowerGap.FrontCluster
import all PowerGap.FrontStart
import all PowerGap.FrontDamp
import all PowerGap.FrontNoLeaves
import all PowerGap.FrontBlock
import all PowerGap.FrontWindow
import all PowerGap.FrontRanges
import all PowerGap.FrontVisits
import all PowerGap.FrontTax
import all PowerGap.FrontPilot
import all PowerGap.FrontFineTime
import all PowerGap.FrontInverse
import all PowerGap.FrontReserves
import all PowerGap.FrontSpan
import all PowerGap.FrontPrecisions
import all PowerGap.FrontGridOK
import all PowerGap.FrontIterations
import all PowerGap.FrontReach
import all PowerGap.FrontScales
import all PowerGap.FrontSelected
import all PowerGap.FrontCore
import all PowerGap.FrontReduction
import all PowerGap.FrontWords
import all PowerGap.FrontCaps
import all PowerGap.FrontCapsJoin
import all PowerGap.FrontControlled
import all PowerGap.FrontForce
import all PowerGap.FrontCharge
import all PowerGap.FrontConstraint
import all PowerGap.FrontMarked
import all PowerGap.FrontExclude
import all PowerGap.FrontJointDamp
import all PowerGap.FrontNoControl
import all PowerGap.FrontFind
import all PowerGap.FrontCost
import all PowerGap.FrontChoice
import all PowerGap.FrontRich
import all PowerGap.FrontObstacle
import all PowerGap.FrontCrowded
import all PowerGap.FrontActual
import all PowerGap.FrontPairModel
import all PowerGap.FrontQuiet
import all PowerGap.FrontQuietScale
import all PowerGap.FrontRange
import all PowerGap.FrontPullback
import all PowerGap.FrontStill
import all PowerGap.FrontTransport
import all PowerGap.FrontNested
import all PowerGap.FrontEvasion
import all PowerGap.FrontDirect
import all PowerGap.FrontProfile
import all PowerGap.FrontParamLength
import all PowerGap.FrontParamCost
import all PowerGap.FrontParamPrice
import all PowerGap.FrontParamGrid
import all PowerGap.FrontParamSchedule
import all PowerGap.FrontParamRatio
import all PowerGap.FrontParamChoice
import all PowerGap.FrontCap
import all PowerGap.FrontStage
import all PowerGap.FrontRatio
import all PowerGap.FrontCounting
import all PowerGap.FrontTolerances
import all PowerGap.FrontScalar
import all PowerGap.FrontChosen
import all PowerGap.FrontFieldRoom
import all PowerGap.FrontFieldWords
import all PowerGap.FrontCaptureScale
import all PowerGap.FrontCapture
import all PowerGap.FrontFieldFixed
import all PowerGap.FrontFieldRanks
import all PowerGap.FrontFieldCapture
import all PowerGap.FrontSimultaneous
import all PowerGap.FrontCommonScale
import all PowerGap.FrontSimFamily
import all PowerGap.FrontFieldLift
import all PowerGap.FrontLongScale
import all PowerGap.FrontProducts
import all PowerGap.FrontHorizon
import all PowerGap.FrontFieldFine
import all PowerGap.FrontFieldData
import all PowerGap.FrontFieldSelect
import all PowerGap.FrontFieldCase
import all PowerGap.FrontIncrement
import all PowerGap.FrontContain
import all PowerGap.FrontRankSum
import all PowerGap.FrontDifference
import all PowerGap.FrontExtDistance
import all PowerGap.FrontExtCapture
import all PowerGap.FrontExtMotion
import all PowerGap.FrontExtOff
import all PowerGap.FrontExtFixed
import all PowerGap.FrontExtField
import all PowerGap.FrontRankWindow
import all PowerGap.FrontWindowCapture
import all PowerGap.FrontExtraRank
import all PowerGap.FrontRankSchedule
import all PowerGap.FrontRankBounds
import all PowerGap.FrontRankChoice
import all PowerGap.FrontRankExtension
import all PowerGap.FrontRankConclusion
import all PowerGap.FrontSupportCut
import all PowerGap.FrontGramRemainder
import all PowerGap.FrontGramProjection
import all PowerGap.FrontResidualNorm
import all PowerGap.FrontResidualCut
import all PowerGap.FrontResidualScale
import all PowerGap.FrontResidualRoom
import all PowerGap.FrontResidualRank
import all PowerGap.FrontUniformScalar
import all PowerGap.FrontUniformRank
import all PowerGap.FrontScalarAngle
import all PowerGap.FrontHarmonicBound
import all PowerGap.FrontHarmonicRank
import all PowerGap.FrontHarmonicScale
import all PowerGap.FrontHarmonic
import all PowerGap.FrontOneRecord
import all PowerGap.FrontHarmonicSpace
import all PowerGap.FrontFourthAlgebra
import all PowerGap.FrontFourthStep
import all PowerGap.FrontFourthSum
import all PowerGap.FrontFourthGram
import all PowerGap.FrontFourthProjection
import all PowerGap.FrontFourthCompress
import all PowerGap.FrontFourthBound
import all PowerGap.FrontFourthMass
import all PowerGap.FrontPairMass
import all PowerGap.FrontPeakTest
import all PowerGap.FrontPeakControl
import all PowerGap.FrontPeakScale
import all PowerGap.FrontPeakCapture
import all PowerGap.FrontOneSlot
import all PowerGap.FrontSlotCov
import all PowerGap.FrontSlotTrace
import all PowerGap.FrontSlotMove
import all PowerGap.FrontSlotFixed
import all PowerGap.FrontSlotNorm
import all PowerGap.FrontSlotCombine
import all PowerGap.FrontPairSlots
import all PowerGap.FrontSpectralFamily
import all PowerGap.FrontPacketBounds
import all PowerGap.FrontCompressedPacket
import all PowerGap.FrontPositiveCut
import all PowerGap.FrontPacketCut
import all PowerGap.FrontSquash
import all PowerGap.FrontPairCost
import all PowerGap.FrontPairRoom
import all PowerGap.FrontPairSaving
import all PowerGap.FrontPairPurity
import all PowerGap.FrontPairProjection
import all PowerGap.FrontTurnCov
import all PowerGap.FrontTurnDrop
import all PowerGap.FrontOrientLaw
import all PowerGap.FrontOrientScale
import all PowerGap.FrontOrientTime
import all PowerGap.FrontClockCap
import all PowerGap.FrontTiltFit
import all PowerGap.FrontTurning
import all PowerGap.FrontTurnQuiet
import all PowerGap.FrontTurnRepeat
import all PowerGap.FrontTurnFit
import all PowerGap.FrontTurnEnd
import all PowerGap.FrontTurnBad
import all PowerGap.FrontProbeFit
import all PowerGap.FrontProbeTime
import all PowerGap.FrontProbeRecord
import all PowerGap.FrontProbeOutput
import all PowerGap.FrontProbeImage
import all PowerGap.FrontProbeFactor
import all PowerGap.FrontNoSample
import all PowerGap.FrontSpread
import all PowerGap.FrontSpreadRoom
import all PowerGap.FrontSampleFit
import all PowerGap.FrontSampleLower
import all PowerGap.FrontSampleSpace
import all PowerGap.FrontSampleError
import all PowerGap.FrontSignLoss
import all PowerGap.FrontSignRaw
import all PowerGap.FrontSignCriterion
import all PowerGap.FrontFlatTrace
import all PowerGap.FrontFlatMove
import all PowerGap.FrontSignSeries
import all PowerGap.FrontSignSum
import all PowerGap.FrontSignBudget
import all PowerGap.FrontLowOrders
import all PowerGap.FrontRawMap
import all PowerGap.FrontOneCut
import all PowerGap.FrontOneVariance
import all PowerGap.FrontForceTriple
import all PowerGap.FrontTighten
import all PowerGap.FrontWideTime
import all PowerGap.FrontWideRank
import all PowerGap.FrontTraceBand
import all PowerGap.FrontBandRank
import all PowerGap.FrontBandFee
import all PowerGap.FrontWideSpread
import all PowerGap.FrontArray
import all PowerGap.FrontArrayCost
import all PowerGap.FrontSteadyTriple
import all PowerGap.FrontForbidCuts
import all PowerGap.FrontRawEnergy
import all PowerGap.FrontPartialEnergy
import all PowerGap.FrontMixEnergy
import all PowerGap.FrontMixtureBound
import all PowerGap.FrontFrameBound
import all PowerGap.FrontMixCut
import all PowerGap.FrontMixSlots
import all PowerGap.FrontSumOperator
import all PowerGap.FrontDoubleRow
import all PowerGap.FrontDoubleMass
import all PowerGap.FrontCrossRows
import all PowerGap.FrontCrossEnergy
import all PowerGap.FrontDoubleSides
import all PowerGap.FrontSynthesis
import all PowerGap.FrontDoubleSingle
import all PowerGap.FrontTileBound
import all PowerGap.FrontTileComplement
import all PowerGap.FrontThreeIndex
import all PowerGap.FrontThreeCut
import all PowerGap.FrontDoubleCuts
import all PowerGap.FrontThreeMass
import all PowerGap.FrontScaleArray
import all PowerGap.FrontNormalize
import all PowerGap.FrontNormalizeTest
import all PowerGap.FrontNormalizeCost
import all PowerGap.FrontNoFourth
import all PowerGap.FrontOneChart
import all PowerGap.FrontOneTwin
import all PowerGap.FrontNoListed
import all PowerGap.FrontTwoChart
import all PowerGap.FrontPairChart
import all PowerGap.FrontChartEnergy
import all PowerGap.FrontNoTripleFlat
import all PowerGap.FrontTailChart
import all PowerGap.FrontAcrossChart
import all PowerGap.FrontSliceTest
import all PowerGap.FrontGateIndex
import all PowerGap.FrontGateFlat
import all PowerGap.FrontScreenedTriple
import all PowerGap.FrontClipAction
import all PowerGap.FrontClipComm
import all PowerGap.FrontScreenMotion
import all PowerGap.FrontTwoScreens
import all PowerGap.FrontNoHarmonic
import all PowerGap.FrontNearOrthogonal
import all PowerGap.FrontAngleMotion
import all PowerGap.FrontFirstSpace
import all PowerGap.FrontFirstJoint
import all PowerGap.FrontProjectionCost
import all PowerGap.FrontInsertionCap
import all PowerGap.FrontCoordinates
import all PowerGap.FrontResidualSpread
import all PowerGap.FrontJointTensor
import all PowerGap.FrontLowResidual
import all PowerGap.FrontAngleDual
import all PowerGap.FrontPeelPrice
import all PowerGap.FrontRemove
import all PowerGap.FrontRemoveRepeat
import all PowerGap.FrontLowRemoval
import all PowerGap.FrontRemovePrice
import all PowerGap.FrontLowFit
import all PowerGap.FrontMaskedEstimate
import all PowerGap.FrontSmallTests
import all PowerGap.FrontManyTests
import all PowerGap.FrontEigenNest
import all PowerGap.FrontAlignTwo
import all PowerGap.FrontSmallerTrace
import all PowerGap.FrontAddedFee
import all PowerGap.FrontFeeRecursion
import all PowerGap.FrontGrowingTail
import all PowerGap.FrontGrowingPrice
import all PowerGap.FrontGrowingCost
import all PowerGap.FrontGrowingSum
import all PowerGap.FrontHighResidual
import all PowerGap.FrontFullRemoval
import all PowerGap.FrontOrderBudget
import all PowerGap.FrontOrderEstimate
import all PowerGap.FrontOrderParts
import all PowerGap.FrontOrderBranch
import all PowerGap.FrontOrderMotion
import all PowerGap.FrontOrderExact
import all PowerGap.FrontOrderInvariant
import all PowerGap.FrontLawSpan
import all PowerGap.FrontLawError
import all PowerGap.FrontMomentTest
import all PowerGap.FrontMomentWords
import all PowerGap.FrontRootWindow
import all PowerGap.FrontRootOrders
import all PowerGap.FrontRootLaw
import all PowerGap.FrontPulseRank
import all PowerGap.FrontPulseNoise
import all PowerGap.FrontPulseData
import all PowerGap.FrontPulseSpan
import all PowerGap.FrontPulseCover
import all PowerGap.FrontPulseBound
import all PowerGap.FrontLineScalar
import all PowerGap.FrontOffBound
import all PowerGap.FrontPolarTest
import all PowerGap.FrontLineCompare
import all PowerGap.FrontLineSum
import all PowerGap.FrontLineTrace
import all PowerGap.FrontTotalTest
import all PowerGap.FrontQuietTrace
import all PowerGap.FrontQuietBudget
import all PowerGap.FrontQuietStep
import all PowerGap.FrontTurnComm
import all PowerGap.FrontTurnLower
import all PowerGap.FrontTurnReverse
import all PowerGap.FrontTurnWord
import all PowerGap.FrontQuietBall
import all PowerGap.FrontBallWord
import all PowerGap.FrontTurnScale
import all PowerGap.FrontTurnInduction
import all PowerGap.FrontTurnDepth
import all PowerGap.FrontTurnPrice
import all PowerGap.FrontNearPair
import all PowerGap.FrontAdjointTest
import all PowerGap.FrontAdjointShift
import all PowerGap.FrontPairFourth
import all PowerGap.FrontPairMargin
import all PowerGap.FrontBallConj
import all PowerGap.FrontBallColumns
import all PowerGap.FrontBallSubtract
import all PowerGap.FrontBallMargin
import all PowerGap.FrontBallSpan
import all PowerGap.FrontBallStart
import all PowerGap.FrontBallEnd
import all PowerGap.FrontMaximumNet
import all PowerGap.FrontNetShift
import all PowerGap.FrontFieldTransit
import all PowerGap.FrontFiniteRotation
import all PowerGap.FrontSignExp
import all PowerGap.FrontSignAxis
import all PowerGap.FrontSignSpace
import all PowerGap.FrontSphereAverage
import all PowerGap.FrontTiltSplit
import all PowerGap.FrontTiltMoment
import all PowerGap.FrontTiltSelect
import all PowerGap.FrontProjectionPath
import all PowerGap.FrontPathAverage
import all PowerGap.FrontPathEnergy
import all PowerGap.FrontResidualPath
import all PowerGap.FrontMeshCut
import all PowerGap.FrontMeshWitness
import all PowerGap.FrontMeshRate
import all PowerGap.FrontMeshLower
import all PowerGap.FrontRotationTail
import all PowerGap.FrontStableTest
import all PowerGap.FrontStableCompose
import all PowerGap.FrontMixedLaw
import all PowerGap.FrontTravelLaw
import all PowerGap.FrontWordWindow
import all PowerGap.FrontLawBudget
import all PowerGap.FrontTravelSpan
import all PowerGap.FrontTravelAtoms
import all PowerGap.FrontTravelDesign
import all PowerGap.FrontTailTrace
import all PowerGap.FrontTailTest
import all PowerGap.FrontTailWeight
import all PowerGap.FrontPaySmall
import all PowerGap.FrontTailAbsorb
import all PowerGap.FrontDrawShift
import all PowerGap.FrontDrawAbsorb
import all PowerGap.FrontWeightPrice
import all PowerGap.FrontTravelMargins
import all PowerGap.FrontTiltWindow
import all PowerGap.FrontTravelEnd
import all PowerGap.FrontNormalWord
import all PowerGap.FrontNormalBall
import all PowerGap.FrontNormalAction
import all PowerGap.FrontNormalInput
import all PowerGap.FrontNormalDiagonal
import all PowerGap.FrontNormalCross
import all PowerGap.FrontPeakMotion
import all PowerGap.FrontPeakProjection
import all PowerGap.FrontNormalSpread
import all PowerGap.FrontTurnEnergy
import all PowerGap.FrontNormalSpan
import all PowerGap.FrontNormalLong
import all PowerGap.FrontNormalColumns
import all PowerGap.FrontInverseSpan
import all PowerGap.FrontNormalMargins
import all PowerGap.FrontNormalNear
import all PowerGap.FrontNormalProduct
import all PowerGap.FrontNormalAverage
import all PowerGap.FrontTravelPair
import all PowerGap.FrontNormalPrice
import all PowerGap.FrontNormalOff
import all PowerGap.FrontNormalUpgrade
import all PowerGap.FrontNormalEnd
import all PowerGap.FrontLineControl
import all PowerGap.FrontColumnEnergy
import all PowerGap.FrontNormalSize
import all PowerGap.FrontNormalMetric
import all PowerGap.FrontCodeBound
import all PowerGap.FrontCodeLocal
import all PowerGap.FrontCodeCount
import all PowerGap.FrontCodeExtract
import all PowerGap.FrontNormalInitial
import all PowerGap.FrontGramCollision
import all PowerGap.FrontGramOrbit
import all PowerGap.FrontPowerResidual
import all PowerGap.FrontResidualTrace
import all PowerGap.FrontPowerTrace
import all PowerGap.FrontTurnAbsorb
import all PowerGap.FrontTurnTiny
import all PowerGap.FrontCosPair
import all PowerGap.FrontCosDouble
import all PowerGap.FrontCosLower
import all PowerGap.FrontCosWeights
import all PowerGap.FrontLagSum
import all PowerGap.FrontCosTotal
import all PowerGap.FrontSpectralCode
import all PowerGap.FrontSpectrumBands
import all PowerGap.FrontBandTotal
import all PowerGap.FrontBandLoss
import all PowerGap.FrontBandSquare
import all PowerGap.FrontBandEstimate
import all PowerGap.FrontAngleBands
import all PowerGap.FrontBandPolar
import all PowerGap.FrontBandAction
import all PowerGap.FrontBandLetters
import all PowerGap.FrontCellAction
import all PowerGap.FrontBandSpace
import all PowerGap.FrontBandOperator
import all PowerGap.FrontSieveTraceList
import all PowerGap.FrontSieveProbeWord
import all PowerGap.FrontSieveProbeCount
import all PowerGap.FrontSieveProbeMean
import all PowerGap.FrontSieveProbeTrace
import all PowerGap.FrontSieveProbeLower
import all PowerGap.FrontSieveProbePrice
import all PowerGap.FrontSieveTraceCross
import all PowerGap.FrontSieveTraceBound
import all PowerGap.FrontSieveTraceProbe
import all PowerGap.FrontSieveTraceWeak
import all PowerGap.FrontSieveTraceDual
import all PowerGap.FrontSieveTracePeel
import all PowerGap.FrontSieveTraceMark
import all PowerGap.FrontSieveTraceDigit
import all PowerGap.FrontSieveTraceMix
import all PowerGap.FrontSieveTracePack
import all PowerGap.FrontSieveTraceFamilies
import all PowerGap.FrontSieveTraceSieve
import all PowerGap.FrontSievePhaseMetric
import all PowerGap.FrontSievePhasePack
import all PowerGap.FrontSievePhaseCompare
import all PowerGap.FrontSievePhaseFusion
import all PowerGap.FrontSievePhaseTree
import all PowerGap.FrontSievePhaseWindow
import all PowerGap.FrontSievePhaseRepeat
import all PowerGap.FrontSievePhaseCount
import all PowerGap.FrontSieveProbeRep
import all PowerGap.FrontSieveProbeEnergy
import all PowerGap.FrontSievePhaseOne
import all PowerGap.FrontSieveBlockVector
import all PowerGap.FrontSieveBlockMetric
import all PowerGap.FrontSieveBlockBracket
import all PowerGap.FrontSieveBlockColumns
import all PowerGap.FrontSieveBlockWords
import all PowerGap.FrontSieveOneSummand
import all PowerGap.FrontSievePhaseQuiet
import all PowerGap.FrontSieveBlockQuiet
import all PowerGap.FrontSieveQuietWords
import all PowerGap.FrontSieveQuietPair
import all PowerGap.FrontSieveNetCost
import all PowerGap.FrontSieveGridCount
import all PowerGap.FrontSieveBlockSteps
import all PowerGap.FrontSieveBlockAscent
import all PowerGap.FrontRealRows
import all PowerGap.FrontBandMotion
import all PowerGap.FrontBandMetric
import all PowerGap.FrontMotionNorm
import all PowerGap.FrontGaugeWords
import all PowerGap.FrontGaugeStep
import all PowerGap.FrontAscentData
import all PowerGap.FrontBandAscent
import all PowerGap.FrontBandTransfer
import all PowerGap.FrontBandProducts
import all PowerGap.FrontBandPrice
import all PowerGap.FrontBandCap
import all PowerGap.FrontBandLabels
import all PowerGap.FrontBandPacking
import all PowerGap.FrontCellCount
import all PowerGap.FrontCellNet
import all PowerGap.FrontCellPower
import all PowerGap.FrontPriceGrid
import all PowerGap.FrontPriceArray
import all PowerGap.FrontPriceChoice
import all PowerGap.FrontGridLogs
import all PowerGap.FrontGridProbe
import all PowerGap.FrontGridDepth
import all PowerGap.FrontGridCell
import all PowerGap.FrontGridCost
import all PowerGap.FrontGridLast
import all PowerGap.FrontGridSpan
import all PowerGap.FrontGridPrecision
import all PowerGap.FrontGridDim
import all PowerGap.FrontGridSavings
import all PowerGap.FrontGridReady
import all PowerGap.FrontGridApply
import all PowerGap.FrontGridBill
import all PowerGap.FrontGridRates
import all PowerGap.FrontGridBands
import all PowerGap.FrontGridUse
import all PowerGap.FrontGridEnd
import all PowerGap.FrontNormalRange
import all PowerGap.FrontRangeAction
import all PowerGap.FrontRangeNet
import all PowerGap.FrontRangeVolume
import all PowerGap.FrontSlow
import all PowerGap.FrontSlowWindow
import all PowerGap.FrontWindowNet
import all PowerGap.FrontWindowPair
import all PowerGap.FrontSliceGap
import all PowerGap.FrontSliceAxis
import all PowerGap.FrontSliceProject
import all PowerGap.FrontSliceAbsorb
import all PowerGap.FrontSliceMean
import all PowerGap.FrontSideSteps
import all PowerGap.FrontSideLaw
import all PowerGap.FrontSidePrice
import all PowerGap.FrontSideRank
import all PowerGap.FrontSeedScreen
import all PowerGap.FrontTwirlBase
import all PowerGap.FrontTwirlMean
import all PowerGap.FrontTwirlEntry
import all PowerGap.FrontTwirlTest
import all PowerGap.FrontTwirlNear
import all PowerGap.FrontTwirlAdmit
import all PowerGap.FrontTwirlLine
import all PowerGap.FrontTwirlSpread
import all PowerGap.FrontTwirlShield
import all PowerGap.FrontTwirlPrice
import all PowerGap.FrontShieldField
import all PowerGap.FrontTwirlTrace
import all PowerGap.FrontScalarCycle
import all PowerGap.FrontTraceCorner
import all PowerGap.FrontTwirlFactor
import all PowerGap.FrontTwirlPair
import all PowerGap.FrontTwirlEnd
import all PowerGap.FrontEnergy
import all PowerGap.FrontEnergyCross
import all PowerGap.FrontEnergyTest
import all PowerGap.FrontDoubleMean
import all PowerGap.FrontMiddleExact
import all PowerGap.FrontMiddleLower
import all PowerGap.FrontMiddleChoice
import all PowerGap.FrontEnergyRound
import all PowerGap.FrontEnergyBucket
import all PowerGap.FrontEnergyGain
import all PowerGap.FrontEnergyRange
import all PowerGap.FrontEnergyPrecision
import all PowerGap.FrontEnergyError
import all PowerGap.FrontEnergyStep
import all PowerGap.FrontEnergyGap
import all PowerGap.FrontEnergySize
import all PowerGap.FrontEnergyIterate
import all PowerGap.FrontEnergyTariff
import all PowerGap.FrontEnergyReserve
import all PowerGap.FrontEnergyBase
import all PowerGap.FrontEnergyStart
import all PowerGap.FrontTraceSeed
import all PowerGap.FrontTraceRates
import all PowerGap.FrontTraceInputs
import all PowerGap.FrontTraceBoost
import all PowerGap.FrontTraceApply
import all PowerGap.FrontTraceEnd
import all PowerGap.FrontNearScalar
import all PowerGap.FrontFrameEstimate
import all PowerGap.FrontExternalMetric
import all PowerGap.FrontExternalSmall
import all PowerGap.FrontExternalPrice
import all PowerGap.FrontExternalRange
import all PowerGap.FrontExternalComm
import all PowerGap.FrontExternalEnd
import all PowerGap.FrontReturnField
import all PowerGap.FrontReturnZero
import all PowerGap.FrontReturnDistance
import all PowerGap.FrontReturnPowers
import all PowerGap.FrontReturnPrice
import all PowerGap.FrontReturnFlat
import all PowerGap.FrontDetectFirst
import all PowerGap.FrontDetectMatrix
import all PowerGap.FrontDetectRank
import all PowerGap.FrontDetectCard
import all PowerGap.FrontDetectDecay
import all PowerGap.FrontDetectScale
import all PowerGap.FrontDetectResonant
import all PowerGap.FrontDetectRebase
import all PowerGap.FrontReturnNet
import all PowerGap.FrontReturnDisk
import all PowerGap.FrontReturnRules
import all PowerGap.FrontReturnWindow
import all PowerGap.FrontReturnApply
import all PowerGap.FrontReturnPoint
import all PowerGap.FrontDetectStart
import all PowerGap.FrontDetectClique
import all PowerGap.FrontDetectCost
import all PowerGap.FrontSignal
import all PowerGap.FrontSelectBoost
import all PowerGap.FrontSelectShort
import all PowerGap.FrontSelectAdvance
import all PowerGap.FrontSelectEnd
import all PowerGap.FrontPowerMass
import all PowerGap.FrontPowerTime
import all PowerGap.FrontPowerStep
import all PowerGap.FrontPowerChoice
import all PowerGap.FrontPowerStable
import all PowerGap.FrontPowerTotal
import all PowerGap.FrontPowerLight
import all PowerGap.FrontPowerOptions
import all PowerGap.FrontPowerTransfer
import all PowerGap.FrontPowerNext
import all PowerGap.FrontPowerEnd
import all PowerGap.FrontDescentPrice
import all PowerGap.FrontDescentBias
import all PowerGap.FrontDescentTrace
import all PowerGap.FrontDescentEnd
import all PowerGap.FrontChooseBase
import all PowerGap.FrontBaseBounds
import all PowerGap.FrontBaseOrder
import all PowerGap.FrontBaseRank
import all PowerGap.FrontBaseLaw
import all PowerGap.FrontSquareRows
import all PowerGap.FrontSquareRange
import all PowerGap.FrontSquareEnd
import all PowerGap.FrontSpreadRemaining
import all PowerGap.FrontGridSignals
import all PowerGap.FrontWaveStep
import all PowerGap.FrontWaveFees
import all PowerGap.FrontWaveEnergy
import all PowerGap.FrontWavePeaks
import all PowerGap.FrontExactBand
import all PowerGap.FrontBandSpin
import all PowerGap.FrontBandWeight
import all PowerGap.FrontBandLarge
import all PowerGap.FrontBandWaves
import all PowerGap.FrontBandPeaks
import all PowerGap.FrontPeakMass
import all PowerGap.FrontPeakFee
import all PowerGap.FrontPeakLight
import all PowerGap.FrontGridStart
import all PowerGap.FrontArcBill
import all PowerGap.FrontLongWindow
import all PowerGap.FrontLongRows
import all PowerGap.FrontLongPrice
import all PowerGap.FrontLongScreen
import all PowerGap.FrontArcResult
import all PowerGap.FrontCommFrame
import all PowerGap.FrontCommMean
import all PowerGap.FrontCommPrice
import all PowerGap.FrontCommSelect
import all PowerGap.FrontSpreadEnd
import all PowerGap.FrontFieldEnd
import all PowerGap.FrontPackingEnd
import all PowerGap.FrontCutoff
import all PowerGap.PriorPacking
import all PowerGap.FrontExact
import all PowerGap.WideTransfer
import Lean

/- The reports below display the main statements and selected inputs.
The final traversal checks every declaration of every local proof module,
including private lemmas and definitions, independently of these reports. -/
#check BGT.Gap.Power.criterion_squared
#print axioms BGT.Gap.Power.criterion_squared
#check BGT.Gap.Power.growth_squared
#print axioms BGT.Gap.Power.growth_squared
#check BGT.Gap.Power.growth_squared_log_ratio
#print axioms BGT.Gap.Power.growth_squared_log_ratio
#check BGT.Gap.Power.growth_squared_relative
#print axioms BGT.Gap.Power.growth_squared_relative
#check BGT.Gap.Power.image_reserve
#print axioms BGT.Gap.Power.image_reserve
#check BGT.Gap.Power.ascent
#print axioms BGT.Gap.Power.ascent
#check BGT.Gap.Power.ascent_binary
#print axioms BGT.Gap.Power.ascent_binary
#check BGT.Gap.Power.ascent_generated
#print axioms BGT.Gap.Power.ascent_generated
#check BGT.Gap.Power.SeriesCriterion.transfer
#print axioms BGT.Gap.Power.SeriesCriterion.transfer
#check BGT.Gap.Power.growth_from_series
#print axioms BGT.Gap.Power.growth_from_series
#check BGT.Gap.Power.grid_growth
#print axioms BGT.Gap.Power.grid_growth
#check BGT.Gap.Power.growth_short_series
#print axioms BGT.Gap.Power.growth_short_series
#check BGT.Gap.Power.splice
#print axioms BGT.Gap.Power.splice
#check BGT.Gap.Power.rebase
#print axioms BGT.Gap.Power.rebase
#check BGT.Gap.Power.escape_power
#print axioms BGT.Gap.Power.escape_power
#check BGT.Gap.Power.section_powers
#print axioms BGT.Gap.Power.section_powers
#check BGT.Gap.Power.restart_section
#print axioms BGT.Gap.Power.restart_section
#check BGT.Gap.Power.growth_subquotient
#print axioms BGT.Gap.Power.growth_subquotient
#check BGT.Gap.Power.normal_generators
#print axioms BGT.Gap.Power.normal_generators
#check BGT.Gap.Power.commutator_generators
#print axioms BGT.Gap.Power.commutator_generators
#check BGT.Gap.Power.derived_generators
#print axioms BGT.Gap.Power.derived_generators
#check BGT.Gap.Power.finite_down_test
#print axioms BGT.Gap.Power.finite_down_test
#check BGT.Gap.Power.growth_derived
#print axioms BGT.Gap.Power.growth_derived
#check BGT.Gap.Power.soluble_growth
#print axioms BGT.Gap.Power.soluble_growth
#check BGT.Gap.Power.Length.pair_not_prime
#print axioms BGT.Gap.Power.Length.pair_not_prime
#check BGT.Gap.Power.Length.weight_lower
#print axioms BGT.Gap.Power.Length.weight_lower
#check BGT.Gap.Power.Length.image_weight
#print axioms BGT.Gap.Power.Length.image_weight
#check BGT.Gap.Power.Length.auto_dvd
#print axioms BGT.Gap.Power.Length.auto_dvd
#check BGT.Gap.Power.Length.projective_degree
#print axioms BGT.Gap.Power.Length.projective_degree
#check BGT.Gap.Power.Length.Earlier.stabilizer
#print axioms BGT.Gap.Power.Length.Earlier.stabilizer
#check BGT.Gap.Power.Length.action_fee
#print axioms BGT.Gap.Power.Length.action_fee
#check BGT.Gap.Power.Length.reduce_prime
#print axioms BGT.Gap.Power.Length.reduce_prime
#check BGT.Gap.Power.two_layers_at
#print axioms BGT.Gap.Power.two_layers_at
#check BGT.Gap.Power.commute_step
#print axioms BGT.Gap.Power.commute_step
#check BGT.Gap.Power.uniform_separation
#print axioms BGT.Gap.Power.uniform_separation
#check BGT.Gap.Power.stationary_layer
#print axioms BGT.Gap.Power.stationary_layer
#check BGT.Gap.Power.Path.double
#print axioms BGT.Gap.Power.Path.double
#check BGT.Gap.Power.Path.count
#print axioms BGT.Gap.Power.Path.count
#check BGT.Gap.Power.Thin.stabilize
#print axioms BGT.Gap.Power.Thin.stabilize
#check BGT.Gap.Power.action_budget
#print axioms BGT.Gap.Power.action_budget
#check BGT.Gap.Power.perfect_reduction
#print axioms BGT.Gap.Power.perfect_reduction
#check BGT.Gap.Power.reach_bracket
#print axioms BGT.Gap.Power.reach_bracket
#check BGT.Gap.Power.Thin.finite_end
#print axioms BGT.Gap.Power.Thin.finite_end
#check BGT.Gap.Power.Thin.image_vn
#print axioms BGT.Gap.Power.Thin.image_vn
#check BGT.Gap.Power.perfect_quotient
#print axioms BGT.Gap.Power.perfect_quotient
#check BGT.Gap.Power.ball_linear
#print axioms BGT.Gap.Power.ball_linear
#check BGT.Gap.Power.log_budget
#print axioms BGT.Gap.Power.log_budget
#check BGT.Gap.Power.growth_or_perfect
#print axioms BGT.Gap.Power.growth_or_perfect
#check BGT.Gap.Power.growth_outside
#print axioms BGT.Gap.Power.growth_outside
#check BGT.Gap.Power.growth_residually_soluble
#print axioms BGT.Gap.Power.growth_residually_soluble
#check BGT.Gap.Power.SeriesAt.simple
#print axioms BGT.Gap.Power.SeriesAt.simple
#check BGT.Gap.Power.Common.series
#print axioms BGT.Gap.Power.Common.series
#check BGT.Gap.Power.Common.virtual
#print axioms BGT.Gap.Power.Common.virtual
#check BGT.Gap.Power.Common.through_diameter
#print axioms BGT.Gap.Power.Common.through_diameter
#check BGT.Gap.Power.common_square
#print axioms BGT.Gap.Power.common_square
#check BGT.Gap.Power.short_series_squared
#print axioms BGT.Gap.Power.short_series_squared
#check BGT.Gap.Power.group_square
#print axioms BGT.Gap.Power.group_square
#check BGT.Gap.Power.simple_square
#print axioms BGT.Gap.Power.simple_square
#check BGT.Gap.Power.Certificate.lower
#print axioms BGT.Gap.Power.Certificate.lower
#check BGT.Gap.Power.Certificate.diameter
#print axioms BGT.Gap.Power.Certificate.diameter
#check BGT.Gap.Power.Test.test_point
#print axioms BGT.Gap.Power.Test.test_point
#check BGT.Gap.Power.Test.select
#print axioms BGT.Gap.Power.Test.select
#check BGT.Gap.Power.Test.clipped_residual
#print axioms BGT.Gap.Power.Test.clipped_residual
#check BGT.Gap.Power.Test.letter_tail
#print axioms BGT.Gap.Power.Test.letter_tail
#check BGT.Gap.Power.Test.scale_cut
#print axioms BGT.Gap.Power.Test.scale_cut
#check BGT.Gap.Power.Wave.smooth
#print axioms BGT.Gap.Power.Wave.smooth
#check BGT.Gap.Power.Wave.smoothing
#print axioms BGT.Gap.Power.Wave.smoothing
#check BGT.Gap.Power.Wave.reach
#print axioms BGT.Gap.Power.Wave.reach
#check BGT.Gap.Power.Test.score_bound
#print axioms BGT.Gap.Power.Test.score_bound
#check BGT.Gap.Power.Test.trace_test
#print axioms BGT.Gap.Power.Test.trace_test
#check BGT.Gap.Power.Test.trace_rank
#print axioms BGT.Gap.Power.Test.trace_rank
#check BGT.Gap.Power.Test.letter_window
#print axioms BGT.Gap.Power.Test.letter_window
#check BGT.Gap.Power.compression
#print axioms BGT.Gap.Power.compression
#check BGT.Gap.Power.Compression.leak_word
#print axioms BGT.Gap.Power.Compression.leak_word
#check BGT.Gap.Power.Displacement.loss_word
#print axioms BGT.Gap.Power.Displacement.loss_word
#check BGT.Gap.Power.Displacement.bracket_small
#print axioms BGT.Gap.Power.Displacement.bracket_small
#check BGT.Gap.Power.Compression.restart
#print axioms BGT.Gap.Power.Compression.restart
#check BGT.Gap.Power.TowerRoom.reentry
#print axioms BGT.Gap.Power.TowerRoom.reentry
#check BGT.Gap.Power.Least.detects
#print axioms BGT.Gap.Power.Least.detects
#check BGT.Gap.Power.Scale.witness
#print axioms BGT.Gap.Power.Scale.witness
#check BGT.Gap.Power.Separated.family
#print axioms BGT.Gap.Power.Separated.family
#check BGT.Gap.Power.ProductCover.quadratic
#print axioms BGT.Gap.Power.ProductCover.quadratic
#check BGT.Gap.Power.quadratic_packing
#print axioms BGT.Gap.Power.quadratic_packing
#check BGT.Gap.Power.Scale.operator_step
#print axioms BGT.Gap.Power.Scale.operator_step
#check BGT.Gap.Power.MatrixBound.iterate
#print axioms BGT.Gap.Power.MatrixBound.iterate
#check BGT.Gap.Power.quadratic_matrix_bound
#print axioms BGT.Gap.Power.quadratic_matrix_bound
#check BGT.Gap.Power.MatrixBound.certificate
#print axioms BGT.Gap.Power.MatrixBound.certificate
#check BGT.Gap.Power.certified_two
#print axioms BGT.Gap.Power.certified_two
#check BGT.Gap.Power.certified_range
#print axioms BGT.Gap.Power.certified_range
#check BGT.Gap.Power.simple_diameter
#print axioms BGT.Gap.Power.simple_diameter
#check BGT.Gap.Power.cubic_of_packing
#print axioms BGT.Gap.Power.cubic_of_packing
#check BGT.Gap.Power.quartic_of_packing
#print axioms BGT.Gap.Power.quartic_of_packing
#check BGT.Gap.Power.ProductCover.from_rotations
#print axioms BGT.Gap.Power.ProductCover.from_rotations
#check BGT.Gap.Power.Compression.reciprocal
#print axioms BGT.Gap.Power.Compression.reciprocal
#check BGT.Gap.Power.Scale.from_rotations
#print axioms BGT.Gap.Power.Scale.from_rotations
#check BGT.Gap.Power.Sequence.certificate
#print axioms BGT.Gap.Power.Sequence.certificate
#check BGT.Gap.Power.RotationSaving.levels
#print axioms BGT.Gap.Power.RotationSaving.levels
#check BGT.Gap.Power.gain_gt
#print axioms BGT.Gap.Power.gain_gt
#check BGT.Gap.Power.gain_of_rotations
#print axioms BGT.Gap.Power.gain_of_rotations
#check BGT.Gap.Power.certified_gain_range
#print axioms BGT.Gap.Power.certified_gain_range
#check BGT.Gap.Power.certified_gain
#print axioms BGT.Gap.Power.certified_gain
#check BGT.Gap.Power.gain_diameter
#print axioms BGT.Gap.Power.gain_diameter
#check BGT.Gap.Power.Fractional.step
#print axioms BGT.Gap.Power.Fractional.step
#check BGT.Gap.Power.Fractional.power
#print axioms BGT.Gap.Power.Fractional.power
#check BGT.Gap.Power.Fractional.round
#print axioms BGT.Gap.Power.Fractional.round
#check BGT.Gap.Power.Fractional.saved
#print axioms BGT.Gap.Power.Fractional.saved
#check BGT.Gap.Power.Fractional.tight
#print axioms BGT.Gap.Power.Fractional.tight
#check BGT.Gap.Power.Fractional.Levels.common
#print axioms BGT.Gap.Power.Fractional.Levels.common
#check BGT.Gap.Power.Fractional.levels
#print axioms BGT.Gap.Power.Fractional.levels
#check BGT.Gap.Power.Fractional.Levels.certificate
#print axioms BGT.Gap.Power.Fractional.Levels.certificate
#check BGT.Gap.Power.exclude_ready
#print axioms BGT.Gap.Power.exclude_ready
#check BGT.Gap.Power.packing_exact
#print axioms BGT.Gap.Power.packing_exact
#check BGT.Gap.Power.endpoint_gt
#print axioms BGT.Gap.Power.endpoint_gt
#check BGT.Gap.Power.commonCoefficient_small
#print axioms BGT.Gap.Power.commonCoefficient_small
#check BGT.Gap.Power.endpoint_certificate
#print axioms BGT.Gap.Power.endpoint_certificate
#check BGT.Gap.Power.certified_endpoint
#print axioms BGT.Gap.Power.certified_endpoint
#check BGT.Gap.Power.certified_upto
#print axioms BGT.Gap.Power.certified_upto
#check BGT.Gap.Power.endpoint_diameter
#print axioms BGT.Gap.Power.endpoint_diameter
#check BGT.Gap.Power.endpoint_eq
#print axioms BGT.Gap.Power.endpoint_eq
#check BGT.Gap.Power.endpoint_improves
#print axioms BGT.Gap.Power.endpoint_improves
#check BGT.Gap.Power.endpoint_above_previous
#print axioms BGT.Gap.Power.endpoint_above_previous
#check BGT.Gap.Power.Rotations.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Sketch.no_design
#check BGT.Gap.Power.Rotations.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Sketch.two_ascents
#check BGT.Gap.Power.certified_relative_endpoint
#print axioms BGT.Gap.Power.certified_relative_endpoint
#check BGT.Gap.Power.certified_relative_upto
#print axioms BGT.Gap.Power.certified_relative_upto
#check BGT.Gap.Power.Ratio.relative_series
#print axioms BGT.Gap.Power.Ratio.relative_series
#check BGT.Gap.Power.Ratio.relative_of_rotation
#print axioms BGT.Gap.Power.Ratio.relative_of_rotation
#check BGT.Gap.Power.Ratio.Result.short
#print axioms BGT.Gap.Power.Ratio.Result.short
#check BGT.Gap.Power.Ratio.RelativeCertificate.growth
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.growth
#check BGT.Gap.Power.Ratio.RelativeCertificate.simple
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.simple
#check BGT.Gap.Power.Ratio.RelativeCertificate.growth_between
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.growth_between
#check BGT.Gap.Power.Ratio.RelativeCertificate.simple_between
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.simple_between
#check BGT.Gap.Power.Ratio.RelativeCertificate.diameter
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.diameter
#check BGT.Gap.Power.Ratio.subpower_bound
#print axioms BGT.Gap.Power.Ratio.subpower_bound
#check BGT.Gap.Power.endpoint_relative_diameter
#print axioms BGT.Gap.Power.endpoint_relative_diameter
#check BGT.Gap.Power.Ratio.RelativeCertificate.diameter_generators
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.diameter_generators
#check BGT.Gap.Power.Ratio.RelativeCertificate.diameter_all
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.diameter_all
#check BGT.Gap.Power.Ratio.RelativeCertificate.diameter_generators_all
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.diameter_generators_all
#check BGT.Gap.Power.Ratio.RelativeCertificate.diameter_subpower
#print axioms BGT.Gap.Power.Ratio.RelativeCertificate.diameter_subpower
#check BGT.Gap.Power.Ratio.CompleteCertificate.local_orders
#print axioms BGT.Gap.Power.Ratio.CompleteCertificate.local_orders
#check BGT.Gap.Power.Ratio.relative_diameter
#print axioms BGT.Gap.Power.Ratio.relative_diameter
#check BGT.Gap.Power.Ratio.order_cover
#print axioms BGT.Gap.Power.Ratio.order_cover
#check BGT.Gap.Power.Ratio.large_rank
#print axioms BGT.Gap.Power.Ratio.large_rank
#check BGT.Gap.Power.Ratio.split
#print axioms BGT.Gap.Power.Ratio.split
#check BGT.Gap.Power.Ratio.Parameters.ball_return
#print axioms BGT.Gap.Power.Ratio.Parameters.ball_return
#check BGT.Gap.Power.Ratio.Complete.certificate
#print axioms BGT.Gap.Power.Ratio.Complete.certificate
#check BGT.Gap.Power.Ratio.coefficient_spec
#print axioms BGT.Gap.Power.Ratio.coefficient_spec
#check BGT.Gap.Power.Rotations.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.no_ready
#print axioms BGT.Gap.Power.Rotations.no_ready
#check BGT.Gap.Power.four_square_large
#print axioms BGT.Gap.Power.four_square_large
#check BGT.Gap.Power.initialDim_large
#print axioms BGT.Gap.Power.initialDim_large
#check BGT.Gap.Power.initialLevel_large
#print axioms BGT.Gap.Power.initialLevel_large
#check BGT.Gap.Power.Rotations.pack_ready
#print axioms BGT.Gap.Power.Rotations.pack_ready
#check BGT.Gap.Power.Rotations.rank_cost
#print axioms BGT.Gap.Power.Rotations.rank_cost
#check BGT.Gap.Power.Rotations.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Sketch.rank_floor
#check BGT.Gap.Power.covered_products_exact
#print axioms BGT.Gap.Power.covered_products_exact
#check BGT.Gap.Power.Rotations.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.rank_scale
#check BGT.Gap.Power.level_start_eq
#print axioms BGT.Gap.Power.level_start_eq
#check BGT.Gap.Power.level_start_exists
#print axioms BGT.Gap.Power.level_start_exists
#check BGT.Gap.Power.startParam_large
#print axioms BGT.Gap.Power.startParam_large
#check BGT.Gap.Power.Test.comm_control
#print axioms BGT.Gap.Power.Test.comm_control
#check BGT.Gap.Power.Test.comm_cost
#print axioms BGT.Gap.Power.Test.comm_cost
#check BGT.Gap.Power.Test.tail_cost
#print axioms BGT.Gap.Power.Test.tail_cost
#check BGT.Gap.Power.Wave.cost_wave
#print axioms BGT.Gap.Power.Wave.cost_wave
#check BGT.Gap.Power.Wave.room_wave
#print axioms BGT.Gap.Power.Wave.room_wave
#check BGT.Gap.Power.Wave.start_wave
#print axioms BGT.Gap.Power.Wave.start_wave
#check BGT.Gap.Power.Test.charge
#print axioms BGT.Gap.Power.Test.charge
#check BGT.Gap.Power.Test.charge_exp
#print axioms BGT.Gap.Power.Test.charge_exp
#check BGT.Gap.Power.Test.charge_low
#print axioms BGT.Gap.Power.Test.charge_low
#check BGT.Gap.Power.Test.signal_cost
#print axioms BGT.Gap.Power.Test.signal_cost
#check BGT.Gap.Power.Test.size_fit
#print axioms BGT.Gap.Power.Test.size_fit
#check BGT.Gap.Power.Compression.jump_word
#print axioms BGT.Gap.Power.Compression.jump_word
#check BGT.Gap.Power.Compression.return_cost
#print axioms BGT.Gap.Power.Compression.return_cost
#check BGT.Gap.Power.Wave.Source.inside
#print axioms BGT.Gap.Power.Wave.Source.inside
#check BGT.Gap.Power.Wave.Source.norm_lower
#print axioms BGT.Gap.Power.Wave.Source.norm_lower
#check BGT.Gap.Power.Wave.Source.return_ball
#print axioms BGT.Gap.Power.Wave.Source.return_ball
#check BGT.Gap.Power.TowerRoom.angle_cost
#print axioms BGT.Gap.Power.TowerRoom.angle_cost
#check BGT.Gap.Power.TowerRoom.big_cast
#print axioms BGT.Gap.Power.TowerRoom.big_cast
#check BGT.Gap.Power.TowerRoom.last_cost
#print axioms BGT.Gap.Power.TowerRoom.last_cost
#check BGT.Gap.Power.TowerRoom.last_small
#print axioms BGT.Gap.Power.TowerRoom.last_small
#check BGT.Gap.Power.TowerRoom.room
#print axioms BGT.Gap.Power.TowerRoom.room
#check BGT.Gap.Power.TowerRoom.seed_len
#print axioms BGT.Gap.Power.TowerRoom.seed_len
#check BGT.Gap.Power.TowerRoom.spin_len
#print axioms BGT.Gap.Power.TowerRoom.spin_len
#check BGT.Gap.Power.TowerRoom.tier_len
#print axioms BGT.Gap.Power.TowerRoom.tier_len
#check BGT.Gap.Power.TowerRoom.all_small
#print axioms BGT.Gap.Power.TowerRoom.all_small
#check BGT.Gap.Power.TowerRoom.decay
#print axioms BGT.Gap.Power.TowerRoom.decay
#check BGT.Gap.Power.TowerRoom.start_angle
#print axioms BGT.Gap.Power.TowerRoom.start_angle
#check BGT.Gap.Power.Least.base
#print axioms BGT.Gap.Power.Least.base
#check BGT.Gap.Power.Least.miss
#print axioms BGT.Gap.Power.Least.miss
#check BGT.Gap.Power.Least.out
#print axioms BGT.Gap.Power.Least.out
#check BGT.Gap.Power.Least.prior_series
#print axioms BGT.Gap.Power.Least.prior_series
#check BGT.Gap.Power.Least.thin
#print axioms BGT.Gap.Power.Least.thin
#check BGT.Gap.Power.Least.wp
#print axioms BGT.Gap.Power.Least.wp
#check BGT.Gap.Power.least
#print axioms BGT.Gap.Power.least
#check BGT.Gap.Power.Least.ker_chain
#print axioms BGT.Gap.Power.Least.ker_chain
#check BGT.Gap.Power.Least.no_normal
#print axioms BGT.Gap.Power.Least.no_normal
#check BGT.Gap.Power.Least.quotient_chain
#print axioms BGT.Gap.Power.Least.quotient_chain
#check BGT.Gap.Power.Least.spin_bound
#print axioms BGT.Gap.Power.Least.spin_bound
#check BGT.Gap.Power.Scale.big
#print axioms BGT.Gap.Power.Scale.big
#check BGT.Gap.Power.Scale.bit_size
#print axioms BGT.Gap.Power.Scale.bit_size
#check BGT.Gap.Power.Scale.enough
#print axioms BGT.Gap.Power.Scale.enough
#check BGT.Gap.Power.Scale.fail
#print axioms BGT.Gap.Power.Scale.fail
#check BGT.Gap.Power.Scale.full
#print axioms BGT.Gap.Power.Scale.full
#check BGT.Gap.Power.TowerRoom.lower
#print axioms BGT.Gap.Power.TowerRoom.lower
#check BGT.Gap.Power.Scale.from_operators
#print axioms BGT.Gap.Power.Scale.from_operators
#check BGT.Gap.Power.Separated.apart
#print axioms BGT.Gap.Power.Separated.apart
#check BGT.Gap.Power.compress_precision
#print axioms BGT.Gap.Power.compress_precision
#check BGT.Gap.Power.build_room
#print axioms BGT.Gap.Power.build_room
#check BGT.Gap.Power.horizon
#print axioms BGT.Gap.Power.horizon
#check BGT.Gap.Power.power_room
#print axioms BGT.Gap.Power.power_room
#check BGT.Gap.Power.level_high
#print axioms BGT.Gap.Power.level_high
#check BGT.Gap.Power.level_step
#print axioms BGT.Gap.Power.level_step
#check BGT.Gap.Power.scale_power
#print axioms BGT.Gap.Power.scale_power
#check BGT.Gap.Power.unit_criterion
#print axioms BGT.Gap.Power.unit_criterion
#check BGT.Gap.Power.MatrixBound.common
#print axioms BGT.Gap.Power.MatrixBound.common
#check BGT.Gap.Power.Sequence.common
#print axioms BGT.Gap.Power.Sequence.common
#check BGT.Gap.Power.power_exchange
#print axioms BGT.Gap.Power.power_exchange
#check BGT.Gap.Power.rotation_precision
#print axioms BGT.Gap.Power.rotation_precision
#check BGT.Gap.Power.Fractional.exchange
#print axioms BGT.Gap.Power.Fractional.exchange
#check BGT.Gap.Power.Fractional.scale
#print axioms BGT.Gap.Power.Fractional.scale
#check BGT.Gap.Power.Ratio.price_pos
#print axioms BGT.Gap.Power.Ratio.price_pos
#check BGT.Gap.Power.Ratio.select_scale
#print axioms BGT.Gap.Power.Ratio.select_scale
#check BGT.Gap.Power.Ratio.stop
#print axioms BGT.Gap.Power.Ratio.stop
#check BGT.Gap.Power.Ratio.target_fit
#print axioms BGT.Gap.Power.Ratio.target_fit
#check BGT.Gap.Power.Ratio.First.no_through
#print axioms BGT.Gap.Power.Ratio.First.no_through
#check BGT.Gap.Power.Ratio.First.realized
#print axioms BGT.Gap.Power.Ratio.First.realized
#check BGT.Gap.Power.Ratio.weight_count
#print axioms BGT.Gap.Power.Ratio.weight_count
#check BGT.Gap.Power.Ratio.average_cut
#print axioms BGT.Gap.Power.Ratio.average_cut
#check BGT.Gap.Power.Ratio.ratio_comm
#print axioms BGT.Gap.Power.Ratio.ratio_comm
#check BGT.Gap.Power.Ratio.relative_cut
#print axioms BGT.Gap.Power.Ratio.relative_cut
#check BGT.Gap.Power.Ratio.residual_cost
#print axioms BGT.Gap.Power.Ratio.residual_cost
#check BGT.Gap.Power.Ratio.Frame.alpha
#print axioms BGT.Gap.Power.Ratio.Frame.alpha
#check BGT.Gap.Power.Ratio.Frame.from_tests
#print axioms BGT.Gap.Power.Ratio.Frame.from_tests
#check BGT.Gap.Power.Ratio.Frame.all_small
#print axioms BGT.Gap.Power.Ratio.Frame.all_small
#check BGT.Gap.Power.Ratio.Frame.decay
#print axioms BGT.Gap.Power.Ratio.Frame.decay
#check BGT.Gap.Power.Ratio.Frame.last_small
#print axioms BGT.Gap.Power.Ratio.Frame.last_small
#check BGT.Gap.Power.Ratio.Frame.start_angle
#print axioms BGT.Gap.Power.Ratio.Frame.start_angle
#check BGT.Gap.Power.Ratio.Frame.apart
#print axioms BGT.Gap.Power.Ratio.Frame.apart
#check BGT.Gap.Power.Ratio.Frame.realize
#print axioms BGT.Gap.Power.Ratio.Frame.realize
#check BGT.Gap.Power.Ratio.Frame.angle_close
#print axioms BGT.Gap.Power.Ratio.Frame.angle_close
#check BGT.Gap.Power.Ratio.Frame.coord_bound
#print axioms BGT.Gap.Power.Ratio.Frame.coord_bound
#check BGT.Gap.Power.Ratio.Frame.coord_close
#print axioms BGT.Gap.Power.Ratio.Frame.coord_close
#check BGT.Gap.Power.Ratio.Frame.coord_eq
#print axioms BGT.Gap.Power.Ratio.Frame.coord_eq
#check BGT.Gap.Power.Ratio.Frame.dim
#print axioms BGT.Gap.Power.Ratio.Frame.dim
#check BGT.Gap.Power.Ratio.Frame.diff_est
#print axioms BGT.Gap.Power.Ratio.Frame.diff_est
#check BGT.Gap.Power.Ratio.Frame.fine
#print axioms BGT.Gap.Power.Ratio.Frame.fine
#check BGT.Gap.Power.Ratio.Frame.wide
#print axioms BGT.Gap.Power.Ratio.Frame.wide
#check BGT.Gap.Power.Ratio.Frame.conjugate_cost
#print axioms BGT.Gap.Power.Ratio.Frame.conjugate_cost
#check BGT.Gap.Power.Ratio.Frame.fine_conjugate
#print axioms BGT.Gap.Power.Ratio.Frame.fine_conjugate
#check BGT.Gap.Power.Ratio.Frame.kernel
#print axioms BGT.Gap.Power.Ratio.Frame.kernel
#check BGT.Gap.Power.Ratio.Frame.through
#print axioms BGT.Gap.Power.Ratio.Frame.through
#check BGT.Gap.Power.Ratio.Frame.alternative
#print axioms BGT.Gap.Power.Ratio.Frame.alternative
#check BGT.Gap.Power.Ratio.parameters
#print axioms BGT.Gap.Power.Ratio.parameters
#check BGT.Gap.Power.Ratio.polynomial
#print axioms BGT.Gap.Power.Ratio.polynomial
#check BGT.Gap.Power.Ratio.two_high
#print axioms BGT.Gap.Power.Ratio.two_high
#check BGT.Gap.Power.Ratio.two_pos
#print axioms BGT.Gap.Power.Ratio.two_pos
#check BGT.Gap.Power.Ratio.Parameters.big
#print axioms BGT.Gap.Power.Ratio.Parameters.big
#check BGT.Gap.Power.Ratio.Parameters.cap
#print axioms BGT.Gap.Power.Ratio.Parameters.cap
#check BGT.Gap.Power.Ratio.Parameters.cast
#print axioms BGT.Gap.Power.Ratio.Parameters.cast
#check BGT.Gap.Power.Ratio.Parameters.dense
#print axioms BGT.Gap.Power.Ratio.Parameters.dense
#check BGT.Gap.Power.Ratio.Parameters.dimension
#print axioms BGT.Gap.Power.Ratio.Parameters.dimension
#check BGT.Gap.Power.Ratio.Parameters.dk
#print axioms BGT.Gap.Power.Ratio.Parameters.dk
#check BGT.Gap.Power.Ratio.Parameters.dsmall
#print axioms BGT.Gap.Power.Ratio.Parameters.dsmall
#check BGT.Gap.Power.Ratio.Parameters.enough
#print axioms BGT.Gap.Power.Ratio.Parameters.enough
#check BGT.Gap.Power.Ratio.Parameters.high_e
#print axioms BGT.Gap.Power.Ratio.Parameters.high_e
#check BGT.Gap.Power.Ratio.Parameters.hp
#print axioms BGT.Gap.Power.Ratio.Parameters.hp
#check BGT.Gap.Power.Ratio.Parameters.hsmall
#print axioms BGT.Gap.Power.Ratio.Parameters.hsmall
#check BGT.Gap.Power.Ratio.Parameters.jp
#print axioms BGT.Gap.Power.Ratio.Parameters.jp
#check BGT.Gap.Power.Ratio.Parameters.logeq
#print axioms BGT.Gap.Power.Ratio.Parameters.logeq
#check BGT.Gap.Power.Ratio.Parameters.logle
#print axioms BGT.Gap.Power.Ratio.Parameters.logle
#check BGT.Gap.Power.Ratio.Parameters.logp
#print axioms BGT.Gap.Power.Ratio.Parameters.logp
#check BGT.Gap.Power.Ratio.Parameters.lp
#print axioms BGT.Gap.Power.Ratio.Parameters.lp
#check BGT.Gap.Power.Ratio.Parameters.me
#print axioms BGT.Gap.Power.Ratio.Parameters.me
#check BGT.Gap.Power.Ratio.Parameters.poly
#print axioms BGT.Gap.Power.Ratio.Parameters.poly
#check BGT.Gap.Power.Ratio.Parameters.words
#print axioms BGT.Gap.Power.Ratio.Parameters.words
#check BGT.Gap.Power.Ratio.Parameters.epos
#print axioms BGT.Gap.Power.Ratio.Parameters.epos
#check BGT.Gap.Power.Ratio.Parameters.fine_size
#print axioms BGT.Gap.Power.Ratio.Parameters.fine_size
#check BGT.Gap.Power.Ratio.Parameters.hj
#print axioms BGT.Gap.Power.Ratio.Parameters.hj
#check BGT.Gap.Power.Ratio.Parameters.hle
#print axioms BGT.Gap.Power.Ratio.Parameters.hle
#check BGT.Gap.Power.Ratio.Parameters.init_size
#print axioms BGT.Gap.Power.Ratio.Parameters.init_size
#check BGT.Gap.Power.Ratio.Parameters.inner
#print axioms BGT.Gap.Power.Ratio.Parameters.inner
#check BGT.Gap.Power.Ratio.Parameters.jb
#print axioms BGT.Gap.Power.Ratio.Parameters.jb
#check BGT.Gap.Power.Ratio.Parameters.jl
#print axioms BGT.Gap.Power.Ratio.Parameters.jl
#check BGT.Gap.Power.Ratio.Parameters.linear_cost
#print axioms BGT.Gap.Power.Ratio.Parameters.linear_cost
#check BGT.Gap.Power.Ratio.Parameters.num
#print axioms BGT.Gap.Power.Ratio.Parameters.num
#check BGT.Gap.Power.Ratio.Parameters.thick
#print axioms BGT.Gap.Power.Ratio.Parameters.thick
#check BGT.Gap.Power.Ratio.Parameters.one
#print axioms BGT.Gap.Power.Ratio.Parameters.one
#check BGT.Gap.Power.Ratio.Parameters.posL
#print axioms BGT.Gap.Power.Ratio.Parameters.posL
#check BGT.Gap.Power.Ratio.Parameters.test_high
#print axioms BGT.Gap.Power.Ratio.Parameters.test_high
#check BGT.Gap.Power.Ratio.Parameters.test_low
#print axioms BGT.Gap.Power.Ratio.Parameters.test_low
#check BGT.Gap.Power.Ratio.Parameters.trace_price
#print axioms BGT.Gap.Power.Ratio.Parameters.trace_price
#check BGT.Gap.Power.Ratio.Parameters.comparison
#print axioms BGT.Gap.Power.Ratio.Parameters.comparison
#check BGT.Gap.Power.Ratio.Parameters.radius
#print axioms BGT.Gap.Power.Ratio.Parameters.radius
#check BGT.Gap.Power.Ratio.Parameters.room
#print axioms BGT.Gap.Power.Ratio.Parameters.room
#check BGT.Gap.Power.Ratio.Parameters.spin_room
#print axioms BGT.Gap.Power.Ratio.Parameters.spin_room
#check BGT.Gap.Power.Ratio.Parameters.volume
#print axioms BGT.Gap.Power.Ratio.Parameters.volume
#check BGT.Gap.Power.Ratio.Parameters.within
#print axioms BGT.Gap.Power.Ratio.Parameters.within
#check BGT.Gap.Power.Ratio.Parameters.scale
#print axioms BGT.Gap.Power.Ratio.Parameters.scale
#check BGT.Gap.Power.Ratio.Parameters.times
#print axioms BGT.Gap.Power.Ratio.Parameters.times
#check BGT.Gap.Power.Ratio.Parameters.tower
#print axioms BGT.Gap.Power.Ratio.Parameters.tower
#check BGT.Gap.Power.Ratio.Parameters.fine
#print axioms BGT.Gap.Power.Ratio.Parameters.fine
#check BGT.Gap.Power.Ratio.Parameters.long
#print axioms BGT.Gap.Power.Ratio.Parameters.long
#check BGT.Gap.Power.Ratio.Parameters.net
#print axioms BGT.Gap.Power.Ratio.Parameters.net
#check BGT.Gap.Power.Ratio.Parameters.return_cost
#print axioms BGT.Gap.Power.Ratio.Parameters.return_cost
#check BGT.Gap.Power.Ratio.Parameters.tiny
#print axioms BGT.Gap.Power.Ratio.Parameters.tiny
#check BGT.Gap.Power.Ratio.Parameters.tiny_last
#print axioms BGT.Gap.Power.Ratio.Parameters.tiny_last
#check BGT.Gap.Power.Ratio.pay_return
#print axioms BGT.Gap.Power.Ratio.pay_return
#check BGT.Gap.Power.Ratio.Parameters.trace_room
#print axioms BGT.Gap.Power.Ratio.Parameters.trace_room
#check BGT.Gap.Power.Ratio.Parameters.wave_cost
#print axioms BGT.Gap.Power.Ratio.Parameters.wave_cost
#check BGT.Gap.Power.Ratio.Parameters.wave_large
#print axioms BGT.Gap.Power.Ratio.Parameters.wave_large
#check BGT.Gap.Power.Ratio.Parameters.wave_start
#print axioms BGT.Gap.Power.Ratio.Parameters.wave_start
#check BGT.Gap.Power.Ratio.Parameters.wave_time
#print axioms BGT.Gap.Power.Ratio.Parameters.wave_time
#check BGT.Gap.Power.Ratio.Parameters.drift
#print axioms BGT.Gap.Power.Ratio.Parameters.drift
#check BGT.Gap.Power.Ratio.Parameters.fit
#print axioms BGT.Gap.Power.Ratio.Parameters.fit
#check BGT.Gap.Power.Ratio.Parameters.score_size
#print axioms BGT.Gap.Power.Ratio.Parameters.score_size
#check BGT.Gap.Power.Ratio.Parameters.score_time
#print axioms BGT.Gap.Power.Ratio.Parameters.score_time
#check BGT.Gap.Power.Ratio.Parameters.cap_bit
#print axioms BGT.Gap.Power.Ratio.Parameters.cap_bit
#check BGT.Gap.Power.Ratio.Parameters.cap_test
#print axioms BGT.Gap.Power.Ratio.Parameters.cap_test
#check BGT.Gap.Power.Ratio.Parameters.cap_wave
#print axioms BGT.Gap.Power.Ratio.Parameters.cap_wave
#check BGT.Gap.Power.Ratio.Parameters.out
#print axioms BGT.Gap.Power.Ratio.Parameters.out
#check BGT.Gap.Power.Ratio.Parameters.overlap
#print axioms BGT.Gap.Power.Ratio.Parameters.overlap
#check BGT.Gap.Power.Ratio.Parameters.base_room
#print axioms BGT.Gap.Power.Ratio.Parameters.base_room
#check BGT.Gap.Power.Ratio.Parameters.estimate
#print axioms BGT.Gap.Power.Ratio.Parameters.estimate
#check BGT.Gap.Power.Ratio.Parameters.dichotomy
#print axioms BGT.Gap.Power.Ratio.Parameters.dichotomy
#check BGT.Gap.Power.Ratio.Parameters.wide_cost
#print axioms BGT.Gap.Power.Ratio.Parameters.wide_cost
#check BGT.Gap.Power.Ratio.Parameters.fit_orders
#print axioms BGT.Gap.Power.Ratio.Parameters.fit_orders
#check BGT.Gap.Power.Ratio.diameter_room
#print axioms BGT.Gap.Power.Ratio.diameter_room
#check BGT.Gap.Power.Ratio.ten_bound
#print axioms BGT.Gap.Power.Ratio.ten_bound
#check BGT.Gap.Power.Rotations.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Sketch.ordinary_payment
#check BGT.Gap.Power.adjusted_pack
#print axioms BGT.Gap.Power.adjusted_pack
#check BGT.Gap.Power.Rotations.Sketch.initial_cover
#print axioms BGT.Gap.Power.Rotations.Sketch.initial_cover
#check BGT.Gap.Power.Rotations.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.Sketch.nested_scale
#print axioms BGT.Gap.Power.Rotations.Sketch.nested_scale
#check BGT.Gap.Power.Rotations.Shorter.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Shorter.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Shorter.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Shorter.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Faster.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Faster.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Faster.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Faster.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Closing.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Closing.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Closing.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Closing.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Pace.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Pace.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Pace.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Pace.Sketch.pilot_scale
#check BGT.Gap.Power.Reserve.bound
#print axioms BGT.Gap.Power.Reserve.bound
#check BGT.Gap.Power.Reserve.fresh
#print axioms BGT.Gap.Power.Reserve.fresh
#check BGT.Gap.Power.Reserve.log_le
#print axioms BGT.Gap.Power.Reserve.log_le
#check BGT.Gap.Power.Reserve.quotient
#print axioms BGT.Gap.Power.Reserve.quotient
#check BGT.Gap.Power.eventually_log_power
#print axioms BGT.Gap.Power.eventually_log_power
#check BGT.Gap.Power.fresh_room
#print axioms BGT.Gap.Power.fresh_room
#check BGT.Gap.Power.SmallCriterion.any_universe
#print axioms BGT.Gap.Power.SmallCriterion.any_universe
#check BGT.Gap.Power.countable_marking
#print axioms BGT.Gap.Power.countable_marking
#check BGT.Gap.Power.mark_gen
#print axioms BGT.Gap.Power.mark_gen
#check BGT.Gap.Power.mark_inv
#print axioms BGT.Gap.Power.mark_inv
#check BGT.Gap.Power.mark_sub
#print axioms BGT.Gap.Power.mark_sub
#check BGT.Gap.Power.mark_unit
#print axioms BGT.Gap.Power.mark_unit
#check BGT.Gap.Power.image_drop
#print axioms BGT.Gap.Power.image_drop
#check BGT.Gap.Power.image_half
#print axioms BGT.Gap.Power.image_half
#check BGT.Gap.Power.image_mass
#print axioms BGT.Gap.Power.image_mass
#check BGT.Gap.Power.mass_eq
#print axioms BGT.Gap.Power.mass_eq
#check BGT.Gap.Power.mass_iff
#print axioms BGT.Gap.Power.mass_iff
#check BGT.Gap.Power.mass_min
#print axioms BGT.Gap.Power.mass_min
#check BGT.Gap.Power.mass_mono
#print axioms BGT.Gap.Power.mass_mono
#check BGT.Gap.Power.pos_ball
#print axioms BGT.Gap.Power.pos_ball
#check BGT.Gap.Power.pos_size
#print axioms BGT.Gap.Power.pos_size
#check BGT.Gap.Power.strict_card
#print axioms BGT.Gap.Power.strict_card
#check BGT.Gap.Power.volume_mono
#print axioms BGT.Gap.Power.volume_mono
#check BGT.Gap.Power.volume_nonneg
#print axioms BGT.Gap.Power.volume_nonneg
#check BGT.Gap.Power.Code.limit
#print axioms BGT.Gap.Power.Code.limit
#check BGT.Gap.Power.Code.mono
#print axioms BGT.Gap.Power.Code.mono
#check BGT.Gap.Power.Code.start
#print axioms BGT.Gap.Power.Code.start
#check BGT.Gap.Power.Code.step
#print axioms BGT.Gap.Power.Code.step
#check BGT.Gap.Power.size_at_least_two
#print axioms BGT.Gap.Power.size_at_least_two
#check BGT.Gap.Power.count_cap
#print axioms BGT.Gap.Power.count_cap
#check BGT.Gap.Power.polylog_room
#print axioms BGT.Gap.Power.polylog_room
#check BGT.Gap.Power.transfer_power
#print axioms BGT.Gap.Power.transfer_power
#check BGT.Gap.Power.grid_interval
#print axioms BGT.Gap.Power.grid_interval
#check BGT.Gap.Power.grid_scale
#print axioms BGT.Gap.Power.grid_scale
#check BGT.Gap.Power.pull_cyclic
#print axioms BGT.Gap.Power.pull_cyclic
#check BGT.Gap.Power.pull_series
#print axioms BGT.Gap.Power.pull_series
#check BGT.Gap.Power.push_series
#print axioms BGT.Gap.Power.push_series
#check BGT.Gap.Power.before_shell
#print axioms BGT.Gap.Power.before_shell
#check BGT.Gap.Power.before_spaced
#print axioms BGT.Gap.Power.before_spaced
#check BGT.Gap.Power.escape_mass
#print axioms BGT.Gap.Power.escape_mass
#check BGT.Gap.Power.count_section
#print axioms BGT.Gap.Power.count_section
#check BGT.Gap.Power.mass_compare
#print axioms BGT.Gap.Power.mass_compare
#check BGT.Gap.Power.mass_section
#print axioms BGT.Gap.Power.mass_section
#check BGT.Gap.Power.section_stabilizes
#print axioms BGT.Gap.Power.section_stabilizes
#check BGT.Gap.Power.derived_budget
#print axioms BGT.Gap.Power.derived_budget
#check BGT.Gap.Power.derived_series
#print axioms BGT.Gap.Power.derived_series
#check BGT.Gap.Power.fourth_interval
#print axioms BGT.Gap.Power.fourth_interval
#check BGT.Gap.Power.fourth_scale
#print axioms BGT.Gap.Power.fourth_scale
#check BGT.Gap.Power.Length.abelian_step
#print axioms BGT.Gap.Power.Length.abelian_step
#check BGT.Gap.Power.Length.central_of_cyclic
#print axioms BGT.Gap.Power.Length.central_of_cyclic
#check BGT.Gap.Power.Length.index_gain
#print axioms BGT.Gap.Power.Length.index_gain
#check BGT.Gap.Power.Length.pair_gain
#print axioms BGT.Gap.Power.Length.pair_gain
#check BGT.Gap.Power.Length.prime_of_weight
#print axioms BGT.Gap.Power.Length.prime_of_weight
#check BGT.Gap.Power.Length.split_weight
#print axioms BGT.Gap.Power.Length.split_weight
#check BGT.Gap.Power.Length.weight_mono
#print axioms BGT.Gap.Power.Length.weight_mono
#check BGT.Gap.Power.Length.weight_mul
#print axioms BGT.Gap.Power.Length.weight_mul
#check BGT.Gap.Power.Length.weight_pos
#print axioms BGT.Gap.Power.Length.weight_pos
#check BGT.Gap.Power.Length.matrixOrder22
#print axioms BGT.Gap.Power.Length.matrixOrder22
#check BGT.Gap.Power.Length.matrixOrder24
#print axioms BGT.Gap.Power.Length.matrixOrder24
#check BGT.Gap.Power.Length.matrixOrder32
#print axioms BGT.Gap.Power.Length.matrixOrder32
#check BGT.Gap.Power.Length.matrixWeight22
#print axioms BGT.Gap.Power.Length.matrixWeight22
#check BGT.Gap.Power.Length.matrixWeight24
#print axioms BGT.Gap.Power.Length.matrixWeight24
#check BGT.Gap.Power.Length.matrixWeight32
#print axioms BGT.Gap.Power.Length.matrixWeight32
#check BGT.Gap.Power.Length.weight_of_prime
#print axioms BGT.Gap.Power.Length.weight_of_prime
#check BGT.Gap.Power.Length.deg_bound
#print axioms BGT.Gap.Power.Length.deg_bound
#check BGT.Gap.Power.Length.deg_mono
#print axioms BGT.Gap.Power.Length.deg_mono
#check BGT.Gap.Power.Length.deg_pair
#print axioms BGT.Gap.Power.Length.deg_pair
#check BGT.Gap.Power.Length.fee_double
#print axioms BGT.Gap.Power.Length.fee_double
#check BGT.Gap.Power.Length.fee_mono
#print axioms BGT.Gap.Power.Length.fee_mono
#check BGT.Gap.Power.Length.large_deg
#print axioms BGT.Gap.Power.Length.large_deg
#check BGT.Gap.Power.Length.matrixWeight23
#print axioms BGT.Gap.Power.Length.matrixWeight23
#check BGT.Gap.Power.Length.orbit_degree
#print axioms BGT.Gap.Power.Length.orbit_degree
#check BGT.Gap.Power.Length.pays21
#print axioms BGT.Gap.Power.Length.pays21
#check BGT.Gap.Power.Length.pays22
#print axioms BGT.Gap.Power.Length.pays22
#check BGT.Gap.Power.Length.pays23
#print axioms BGT.Gap.Power.Length.pays23
#check BGT.Gap.Power.Length.pays24
#print axioms BGT.Gap.Power.Length.pays24
#check BGT.Gap.Power.Length.pays32
#print axioms BGT.Gap.Power.Length.pays32
#check BGT.Gap.Power.Length.pays_mono
#print axioms BGT.Gap.Power.Length.pays_mono
#check BGT.Gap.Power.Length.projective_large
#print axioms BGT.Gap.Power.Length.projective_large
#check BGT.Gap.Power.Length.small_deg
#print axioms BGT.Gap.Power.Length.small_deg
#check BGT.Gap.Power.Length.wide_fee
#print axioms BGT.Gap.Power.Length.wide_fee
#check BGT.Gap.Power.Length.Earlier.half
#print axioms BGT.Gap.Power.Length.Earlier.half
#check BGT.Gap.Power.Length.Earlier.mono
#print axioms BGT.Gap.Power.Length.Earlier.mono
#check BGT.Gap.Power.Length.by_flag
#print axioms BGT.Gap.Power.Length.by_flag
#check BGT.Gap.Power.Length.elementary_step
#print axioms BGT.Gap.Power.Length.elementary_step
#check BGT.Gap.Power.Length.maximal_case
#print axioms BGT.Gap.Power.Length.maximal_case
#check BGT.Gap.Power.Length.primitive_case
#print axioms BGT.Gap.Power.Length.primitive_case
#check BGT.Gap.Power.Length.core_bound
#print axioms BGT.Gap.Power.Length.core_bound
#check BGT.Gap.Power.Length.earlier
#print axioms BGT.Gap.Power.Length.earlier
#check BGT.Gap.Power.Length.kill_weight
#print axioms BGT.Gap.Power.Length.kill_weight
#check BGT.Gap.Power.Length.nonscalar
#print axioms BGT.Gap.Power.Length.nonscalar
#check BGT.Gap.Power.Length.projective
#print axioms BGT.Gap.Power.Length.projective
#check BGT.Gap.Power.Length.simple_case
#print axioms BGT.Gap.Power.Length.simple_case
#check BGT.Gap.Power.Length.step_dimension
#print axioms BGT.Gap.Power.Length.step_dimension
#check BGT.Gap.Power.Length.field_bound
#print axioms BGT.Gap.Power.Length.field_bound
#check BGT.Gap.Power.Length.prime_bound
#print axioms BGT.Gap.Power.Length.prime_bound
#check BGT.Gap.Power.two_layers
#print axioms BGT.Gap.Power.two_layers
#check BGT.Gap.Power.commute_powers
#print axioms BGT.Gap.Power.commute_powers
#check BGT.Gap.Power.generatedPowers_le
#print axioms BGT.Gap.Power.generatedPowers_le
#check BGT.Gap.Power.step_le
#print axioms BGT.Gap.Power.step_le
#check BGT.Gap.Power.step_mono
#print axioms BGT.Gap.Power.step_mono
#check BGT.Gap.Power.zero_of_prime_powers
#print axioms BGT.Gap.Power.zero_of_prime_powers
#check BGT.Gap.Power.first_layer
#print axioms BGT.Gap.Power.first_layer
#check BGT.Gap.Power.symbol_pow
#print axioms BGT.Gap.Power.symbol_pow
#check BGT.Gap.Power.trivialMod.bound
#print axioms BGT.Gap.Power.trivialMod.bound
#check BGT.Gap.Power.trivialMod.descend
#print axioms BGT.Gap.Power.trivialMod.descend
#check BGT.Gap.Power.trivialMod.shift
#print axioms BGT.Gap.Power.trivialMod.shift
#check BGT.Gap.Power.zero_symbol
#print axioms BGT.Gap.Power.zero_symbol
#check BGT.Gap.Power.Path.bracket
#print axioms BGT.Gap.Power.Path.bracket
#check BGT.Gap.Power.Path.down
#print axioms BGT.Gap.Power.Path.down
#check BGT.Gap.Power.Path.mono
#print axioms BGT.Gap.Power.Path.mono
#check BGT.Gap.Power.Path.smaller
#print axioms BGT.Gap.Power.Path.smaller
#check BGT.Gap.Power.shortAt.comm
#print axioms BGT.Gap.Power.shortAt.comm
#check BGT.Gap.Power.shortAt.mono
#print axioms BGT.Gap.Power.shortAt.mono
#check BGT.Gap.Power.Path.stop
#print axioms BGT.Gap.Power.Path.stop
#check BGT.Gap.Power.Thin.actions
#print axioms BGT.Gap.Power.Thin.actions
#check BGT.Gap.Power.Thin.chain
#print axioms BGT.Gap.Power.Thin.chain
#check BGT.Gap.Power.Thin.derived_eq
#print axioms BGT.Gap.Power.Thin.derived_eq
#check BGT.Gap.Power.Thin.early
#print axioms BGT.Gap.Power.Thin.early
#check BGT.Gap.Power.Thin.relative
#print axioms BGT.Gap.Power.Thin.relative
#check BGT.Gap.Power.Thin.stationary
#print axioms BGT.Gap.Power.Thin.stationary
#check BGT.Gap.Power.shortAt.layer
#print axioms BGT.Gap.Power.shortAt.layer
#check BGT.Gap.Power.width_mono
#print axioms BGT.Gap.Power.width_mono
#check BGT.Gap.Power.width_succ
#print axioms BGT.Gap.Power.width_succ
#check BGT.Gap.Power.Thin.fg
#print axioms BGT.Gap.Power.Thin.fg
#check BGT.Gap.Power.Thin.perfect
#print axioms BGT.Gap.Power.Thin.perfect
#check BGT.Gap.Power.Thin.short
#print axioms BGT.Gap.Power.Thin.short
#check BGT.Gap.Power.Thin.stationary_at
#print axioms BGT.Gap.Power.Thin.stationary_at
#check BGT.Gap.Power.depth_bound
#print axioms BGT.Gap.Power.depth_bound
#check BGT.Gap.Power.depth_split
#print axioms BGT.Gap.Power.depth_split
#check BGT.Gap.Power.generator_budget
#print axioms BGT.Gap.Power.generator_budget
#check BGT.Gap.Power.product_budget
#print axioms BGT.Gap.Power.product_budget
#check BGT.Gap.Power.width_bound
#print axioms BGT.Gap.Power.width_bound
#check BGT.Gap.Power.Thin.early_finite_down
#print axioms BGT.Gap.Power.Thin.early_finite_down
#check BGT.Gap.Power.Thin.quotient
#print axioms BGT.Gap.Power.Thin.quotient
#check BGT.Gap.Power.Thin.reach
#print axioms BGT.Gap.Power.Thin.reach
#check BGT.Gap.Power.Thin.virtually_nilpotent
#print axioms BGT.Gap.Power.Thin.virtually_nilpotent
#check BGT.Gap.Power.early_budget
#print axioms BGT.Gap.Power.early_budget
#check BGT.Gap.Power.radius_test
#print axioms BGT.Gap.Power.radius_test
#check BGT.Gap.Power.PerfectTerm.transfer
#print axioms BGT.Gap.Power.PerfectTerm.transfer
#check BGT.Gap.Power.term_from_ball
#print axioms BGT.Gap.Power.term_from_ball
#check BGT.Gap.Power.transfer_vn
#print axioms BGT.Gap.Power.transfer_vn
#check BGT.Gap.Power.ResiduallySoluble.perfect
#print axioms BGT.Gap.Power.ResiduallySoluble.perfect
#check BGT.Gap.Power.growth_without_term
#print axioms BGT.Gap.Power.growth_without_term
#check BGT.Gap.Power.perfect_inside
#print axioms BGT.Gap.Power.perfect_inside
#check BGT.Gap.Power.SeriesAt.inside
#print axioms BGT.Gap.Power.SeriesAt.inside
#check BGT.Gap.Power.SeriesAt.map
#print axioms BGT.Gap.Power.SeriesAt.map
#check BGT.Gap.Power.SeriesAt.mono
#print axioms BGT.Gap.Power.SeriesAt.mono
#check BGT.Gap.Power.series_of_short
#print axioms BGT.Gap.Power.series_of_short
#check BGT.Gap.Power.short_of_series
#print axioms BGT.Gap.Power.short_of_series
#check BGT.Gap.Power.Common.simple
#print axioms BGT.Gap.Power.Common.simple
#check BGT.Gap.Power.small_model
#print axioms BGT.Gap.Power.small_model
#check BGT.Gap.Power.square_at_tenth
#print axioms BGT.Gap.Power.square_at_tenth
#check BGT.Gap.Power.square_small
#print axioms BGT.Gap.Power.square_small
#check BGT.Gap.Power.tenth_le
#print axioms BGT.Gap.Power.tenth_le
#check BGT.Gap.Power.tenth_log
#print axioms BGT.Gap.Power.tenth_log
#check BGT.Gap.Power.tenth_lt
#print axioms BGT.Gap.Power.tenth_lt
#check BGT.Gap.Power.tenth_one
#print axioms BGT.Gap.Power.tenth_one
#check BGT.Gap.Power.ball_le_order
#print axioms BGT.Gap.Power.ball_le_order
#check BGT.Gap.Power.ball_mono
#print axioms BGT.Gap.Power.ball_mono
#check BGT.Gap.Power.ball_pos
#print axioms BGT.Gap.Power.ball_pos
#check BGT.Gap.Power.ball_two
#print axioms BGT.Gap.Power.ball_two
#check BGT.Gap.Power.diam_of_cover
#print axioms BGT.Gap.Power.diam_of_cover
#check BGT.Gap.Power.walk_of_ball
#print axioms BGT.Gap.Power.walk_of_ball
#check BGT.Gap.Power.square_room
#print axioms BGT.Gap.Power.square_room
#check BGT.Gap.Power.Test.Potential.at_minimum
#print axioms BGT.Gap.Power.Test.Potential.at_minimum
#check BGT.Gap.Power.Test.Potential.exists_good
#print axioms BGT.Gap.Power.Test.Potential.exists_good
#check BGT.Gap.Power.Test.Potential.op_add
#print axioms BGT.Gap.Power.Test.Potential.op_add
#check BGT.Gap.Power.Test.Potential.op_total
#print axioms BGT.Gap.Power.Test.Potential.op_total
#check BGT.Gap.Power.Test.Potential.quadratic_bound
#print axioms BGT.Gap.Power.Test.Potential.quadratic_bound
#check BGT.Gap.Power.Test.line_deriv
#print axioms BGT.Gap.Power.Test.line_deriv
#check BGT.Gap.Power.Test.line_zero
#print axioms BGT.Gap.Power.Test.line_zero
#check BGT.Gap.Power.Test.second_nonneg
#print axioms BGT.Gap.Power.Test.second_nonneg
#check BGT.Gap.Power.Test.Potential.deriv_inv_pow
#print axioms BGT.Gap.Power.Test.Potential.deriv_inv_pow
#check BGT.Gap.Power.Test.Potential.dot_deriv
#print axioms BGT.Gap.Power.Test.Potential.dot_deriv
#check BGT.Gap.Power.Test.Potential.linear_bound
#print axioms BGT.Gap.Power.Test.Potential.linear_bound
#check BGT.Gap.Power.Test.Potential.linear_drop
#print axioms BGT.Gap.Power.Test.Potential.linear_drop
#check BGT.Gap.Power.Test.Potential.op_linear
#print axioms BGT.Gap.Power.Test.Potential.op_linear
#check BGT.Gap.Power.Test.Potential.op_reciprocal
#print axioms BGT.Gap.Power.Test.Potential.op_reciprocal
#check BGT.Gap.Power.Test.Potential.Spread.bound
#print axioms BGT.Gap.Power.Test.Potential.Spread.bound
#check BGT.Gap.Power.Test.Potential.Spread.cost
#print axioms BGT.Gap.Power.Test.Potential.Spread.cost
#check BGT.Gap.Power.Test.Potential.Spread.drop
#print axioms BGT.Gap.Power.Test.Potential.Spread.drop
#check BGT.Gap.Power.Test.sum_forced
#print axioms BGT.Gap.Power.Test.sum_forced
#check BGT.Gap.Power.Test.Form.component
#print axioms BGT.Gap.Power.Test.Form.component
#check BGT.Gap.Power.Test.Form.cont
#print axioms BGT.Gap.Power.Test.Form.cont
#check BGT.Gap.Power.Test.Form.deriv
#print axioms BGT.Gap.Power.Test.Form.deriv
#check BGT.Gap.Power.Test.Form.nonneg
#print axioms BGT.Gap.Power.Test.Form.nonneg
#check BGT.Gap.Power.Test.Form.op_shifted
#print axioms BGT.Gap.Power.Test.Form.op_shifted
#check BGT.Gap.Power.Test.Form.prod
#print axioms BGT.Gap.Power.Test.Form.prod
#check BGT.Gap.Power.Test.Form.spread
#print axioms BGT.Gap.Power.Test.Form.spread
#check BGT.Gap.Power.Test.Form.rotate_apply
#print axioms BGT.Gap.Power.Test.Form.rotate_apply
#check BGT.Gap.Power.Test.Form.rotate_energy
#print axioms BGT.Gap.Power.Test.Form.rotate_energy
#check BGT.Gap.Power.Test.Form.rotate_trace
#print axioms BGT.Gap.Power.Test.Form.rotate_trace
#check BGT.Gap.Power.Test.Form.rotate_value
#print axioms BGT.Gap.Power.Test.Form.rotate_value
#check BGT.Gap.Power.Test.from_signed
#print axioms BGT.Gap.Power.Test.from_signed
#check BGT.Gap.Power.Test.back_diag
#print axioms BGT.Gap.Power.Test.back_diag
#check BGT.Gap.Power.Test.back_len
#print axioms BGT.Gap.Power.Test.back_len
#check BGT.Gap.Power.Test.back_sym
#print axioms BGT.Gap.Power.Test.back_sym
#check BGT.Gap.Power.Test.clip_nonneg
#print axioms BGT.Gap.Power.Test.clip_nonneg
#check BGT.Gap.Power.Test.clipped_energy
#print axioms BGT.Gap.Power.Test.clipped_energy
#check BGT.Gap.Power.Test.clipped_rank
#print axioms BGT.Gap.Power.Test.clipped_rank
#check BGT.Gap.Power.Test.clipped_trace
#print axioms BGT.Gap.Power.Test.clipped_trace
#check BGT.Gap.Power.Test.contract_diag
#print axioms BGT.Gap.Power.Test.contract_diag
#check BGT.Gap.Power.Test.residual_laws
#print axioms BGT.Gap.Power.Test.residual_laws
#check BGT.Gap.Power.Test.residual_minimal
#print axioms BGT.Gap.Power.Test.residual_minimal
#check BGT.Gap.Power.Test.triangular_tail
#print axioms BGT.Gap.Power.Test.triangular_tail
#check BGT.Gap.Power.Test.retain
#print axioms BGT.Gap.Power.Test.retain
#check BGT.Gap.Power.Test.slice_energy
#print axioms BGT.Gap.Power.Test.slice_energy
#check BGT.Gap.Power.Wave.drift_add
#print axioms BGT.Gap.Power.Wave.drift_add
#check BGT.Gap.Power.Wave.drift_eq
#print axioms BGT.Gap.Power.Wave.drift_eq
#check BGT.Gap.Power.Wave.drift_zero
#print axioms BGT.Gap.Power.Wave.drift_zero
#check BGT.Gap.Power.Wave.pair_bound
#print axioms BGT.Gap.Power.Wave.pair_bound
#check BGT.Gap.Power.Wave.pair_comm
#print axioms BGT.Gap.Power.Wave.pair_comm
#check BGT.Gap.Power.Wave.pair_eq
#print axioms BGT.Gap.Power.Wave.pair_eq
#check BGT.Gap.Power.Wave.pair_step
#print axioms BGT.Gap.Power.Wave.pair_step
#check BGT.Gap.Power.Wave.step_diff
#print axioms BGT.Gap.Power.Wave.step_diff
#check BGT.Gap.Power.Wave.support_add
#print axioms BGT.Gap.Power.Wave.support_add
#check BGT.Gap.Power.Wave.support_mean
#print axioms BGT.Gap.Power.Wave.support_mean
#check BGT.Gap.Power.Wave.support_step
#print axioms BGT.Gap.Power.Wave.support_step
#check BGT.Gap.Power.Wave.state
#print axioms BGT.Gap.Power.Wave.state
#check BGT.Gap.Power.Wave.jump_support
#print axioms BGT.Gap.Power.Wave.jump_support
#check BGT.Gap.Power.Wave.ramp_en
#print axioms BGT.Gap.Power.Wave.ramp_en
#check BGT.Gap.Power.Wave.ramp_jump
#print axioms BGT.Gap.Power.Wave.ramp_jump
#check BGT.Gap.Power.Wave.ramp_mass
#print axioms BGT.Gap.Power.Wave.ramp_mass
#check BGT.Gap.Power.Wave.ramp_support
#print axioms BGT.Gap.Power.Wave.ramp_support
#check BGT.Gap.Power.Wave.slide
#print axioms BGT.Gap.Power.Wave.slide
#check BGT.Gap.Power.Wave.block
#print axioms BGT.Gap.Power.Wave.block
#check BGT.Gap.Power.Wave.initial
#print axioms BGT.Gap.Power.Wave.initial
#check BGT.Gap.Power.Wave.Source.positive
#print axioms BGT.Gap.Power.Wave.Source.positive
#check BGT.Gap.Power.Wave.disjoint
#print axioms BGT.Gap.Power.Wave.disjoint
#check BGT.Gap.Power.Wave.escape
#print axioms BGT.Gap.Power.Wave.escape
#check BGT.Gap.Power.Wave.normalized
#print axioms BGT.Gap.Power.Wave.normalized
#check BGT.Gap.Power.Wave.source
#print axioms BGT.Gap.Power.Wave.source
#check BGT.Gap.Power.Test.Score.first
#print axioms BGT.Gap.Power.Test.Score.first
#check BGT.Gap.Power.Test.Score.second
#print axioms BGT.Gap.Power.Test.Score.second
#check BGT.Gap.Power.Test.triangle_bound
#print axioms BGT.Gap.Power.Test.triangle_bound
#check BGT.Gap.Power.Test.adjoint
#print axioms BGT.Gap.Power.Test.adjoint
#check BGT.Gap.Power.Test.center_dot
#print axioms BGT.Gap.Power.Test.center_dot
#check BGT.Gap.Power.Test.center_len
#print axioms BGT.Gap.Power.Test.center_len
#check BGT.Gap.Power.Test.center_zero
#print axioms BGT.Gap.Power.Test.center_zero
#check BGT.Gap.Power.Test.peak
#print axioms BGT.Gap.Power.Test.peak
#check BGT.Gap.Power.Test.test_bound
#print axioms BGT.Gap.Power.Test.test_bound
#check BGT.Gap.Power.Test.shifted_increment
#print axioms BGT.Gap.Power.Test.shifted_increment
#check BGT.Gap.Power.Test.shifted_score
#print axioms BGT.Gap.Power.Test.shifted_score
#check BGT.Gap.Power.Test.count_probes
#print axioms BGT.Gap.Power.Test.count_probes
#check BGT.Gap.Power.Displacement.bracket_diff
#print axioms BGT.Gap.Power.Displacement.bracket_diff
#check BGT.Gap.Power.Displacement.loss_step
#print axioms BGT.Gap.Power.Displacement.loss_step
#check BGT.Gap.Power.compress_lower
#print axioms BGT.Gap.Power.compress_lower
#check BGT.Gap.Power.compress_one
#print axioms BGT.Gap.Power.compress_one
#check BGT.Gap.Power.compress_pair
#print axioms BGT.Gap.Power.compress_pair
#check BGT.Gap.Power.compress_products
#print axioms BGT.Gap.Power.compress_products
#check BGT.Gap.Power.small_power
#print axioms BGT.Gap.Power.small_power
#check BGT.Gap.Power.choose_level
#print axioms BGT.Gap.Power.choose_level
#check BGT.Gap.Power.coefficient_at
#print axioms BGT.Gap.Power.coefficient_at
#check BGT.Gap.Power.coefficient_pos
#print axioms BGT.Gap.Power.coefficient_pos
#check BGT.Gap.Power.coefficient_small
#print axioms BGT.Gap.Power.coefficient_small
#check BGT.Gap.Power.low_volume
#print axioms BGT.Gap.Power.low_volume
#check BGT.Gap.Power.scale_fit
#print axioms BGT.Gap.Power.scale_fit
#check BGT.Gap.Power.power_room_real
#print axioms BGT.Gap.Power.power_room_real
#check BGT.Gap.Power.gain_le
#print axioms BGT.Gap.Power.gain_le
#check BGT.Gap.Power.gain_ratio
#print axioms BGT.Gap.Power.gain_ratio
#check BGT.Gap.Power.Fractional.bound
#print axioms BGT.Gap.Power.Fractional.bound
#check BGT.Gap.Power.Fractional.dim
#print axioms BGT.Gap.Power.Fractional.dim
#check BGT.Gap.Power.Fractional.high
#print axioms BGT.Gap.Power.Fractional.high
#check BGT.Gap.Power.Fractional.low
#print axioms BGT.Gap.Power.Fractional.low
#check BGT.Gap.Power.Fractional.positive
#print axioms BGT.Gap.Power.Fractional.positive
#check BGT.Gap.Power.Fractional.start
#print axioms BGT.Gap.Power.Fractional.start
#check BGT.Gap.Power.Ratio.First.earlier
#print axioms BGT.Gap.Power.Ratio.First.earlier
#check BGT.Gap.Power.Ratio.First.escape
#print axioms BGT.Gap.Power.Ratio.First.escape
#check BGT.Gap.Power.Ratio.First.log_lower
#print axioms BGT.Gap.Power.Ratio.First.log_lower
#check BGT.Gap.Power.Ratio.First.lower
#print axioms BGT.Gap.Power.Ratio.First.lower
#check BGT.Gap.Power.Ratio.First.miss
#print axioms BGT.Gap.Power.Ratio.First.miss
#check BGT.Gap.Power.Ratio.First.positive
#print axioms BGT.Gap.Power.Ratio.First.positive
#check BGT.Gap.Power.Ratio.First.strict
#print axioms BGT.Gap.Power.Ratio.First.strict
#check BGT.Gap.Power.Ratio.choose_first
#print axioms BGT.Gap.Power.Ratio.choose_first
#check BGT.Gap.Power.Ratio.First.close_radius
#print axioms BGT.Gap.Power.Ratio.First.close_radius
#check BGT.Gap.Power.Ratio.First.factor
#print axioms BGT.Gap.Power.Ratio.First.factor
#check BGT.Gap.Power.Ratio.First.return_chain
#print axioms BGT.Gap.Power.Ratio.First.return_chain
#check BGT.Gap.Power.Ratio.First.spend
#print axioms BGT.Gap.Power.Ratio.First.spend
#check BGT.Gap.Power.Ratio.First.trivial
#print axioms BGT.Gap.Power.Ratio.First.trivial
#check BGT.Gap.Power.Ratio.pay
#print axioms BGT.Gap.Power.Ratio.pay
#check BGT.Gap.Power.Ratio.Data.centers
#print axioms BGT.Gap.Power.Ratio.Data.centers
#check BGT.Gap.Power.Ratio.Data.short
#print axioms BGT.Gap.Power.Ratio.Data.short
#check BGT.Gap.Power.Ratio.Realized.short
#print axioms BGT.Gap.Power.Ratio.Realized.short
#check BGT.Gap.Power.Ratio.bridge
#print axioms BGT.Gap.Power.Ratio.bridge
#check BGT.Gap.Power.Ratio.exists_working
#print axioms BGT.Gap.Power.Ratio.exists_working
#check BGT.Gap.Power.Ratio.range
#print axioms BGT.Gap.Power.Ratio.range
#check BGT.Gap.Power.Ratio.Works.series
#print axioms BGT.Gap.Power.Ratio.Works.series
#check BGT.Gap.Power.Ratio.series_of_split
#print axioms BGT.Gap.Power.Ratio.series_of_split
#check BGT.Gap.Power.Ratio.digit_room
#print axioms BGT.Gap.Power.Ratio.digit_room
#check BGT.Gap.Power.Ratio.digits
#print axioms BGT.Gap.Power.Ratio.digits
#check BGT.Gap.Power.Ratio.rank_of_chain
#print axioms BGT.Gap.Power.Ratio.rank_of_chain
#check BGT.Gap.Power.Ratio.Overlap.alpha
#print axioms BGT.Gap.Power.Ratio.Overlap.alpha
#check BGT.Gap.Power.Ratio.Overlap.card_pos
#print axioms BGT.Gap.Power.Ratio.Overlap.card_pos
#check BGT.Gap.Power.Ratio.Overlap.pair
#print axioms BGT.Gap.Power.Ratio.Overlap.pair
#check BGT.Gap.Power.Ratio.Overlap.sub
#print axioms BGT.Gap.Power.Ratio.Overlap.sub
#check BGT.Gap.Power.Ratio.Overlap.typical
#print axioms BGT.Gap.Power.Ratio.Overlap.typical
#check BGT.Gap.Power.Ratio.short_overlap
#print axioms BGT.Gap.Power.Ratio.short_overlap
#check BGT.Gap.Power.Ratio.Overlap.compare
#print axioms BGT.Gap.Power.Ratio.Overlap.compare
#check BGT.Gap.Power.Ratio.Overlap.motion
#print axioms BGT.Gap.Power.Ratio.Overlap.motion
#check BGT.Gap.Power.Ratio.Overlap.power_le
#print axioms BGT.Gap.Power.Ratio.Overlap.power_le
#check BGT.Gap.Power.Ratio.Overlap.jump
#print axioms BGT.Gap.Power.Ratio.Overlap.jump
#check BGT.Gap.Power.Ratio.Overlap.shifted
#print axioms BGT.Gap.Power.Ratio.Overlap.shifted
#check BGT.Gap.Power.Ratio.Overlap.wave_pair
#print axioms BGT.Gap.Power.Ratio.Overlap.wave_pair
#check BGT.Gap.Power.Ratio.smooth
#print axioms BGT.Gap.Power.Ratio.smooth
#check BGT.Gap.Power.Ratio.state
#print axioms BGT.Gap.Power.Ratio.state
#check BGT.Gap.Power.Ratio.Overlap.escape
#print axioms BGT.Gap.Power.Ratio.Overlap.escape
#check BGT.Gap.Power.Ratio.Overlap.smooth_wave
#print axioms BGT.Gap.Power.Ratio.Overlap.smooth_wave
#check BGT.Gap.Power.Ratio.Overlap.word
#print axioms BGT.Gap.Power.Ratio.Overlap.word
#check BGT.Gap.Power.Ratio.relative_block
#print axioms BGT.Gap.Power.Ratio.relative_block
#check BGT.Gap.Power.Ratio.drift_scale
#print axioms BGT.Gap.Power.Ratio.drift_scale
#check BGT.Gap.Power.Ratio.mean_contraction
#print axioms BGT.Gap.Power.Ratio.mean_contraction
#check BGT.Gap.Power.Ratio.mean_drift
#print axioms BGT.Gap.Power.Ratio.mean_drift
#check BGT.Gap.Power.Ratio.mean_low
#print axioms BGT.Gap.Power.Ratio.mean_low
#check BGT.Gap.Power.Ratio.mean_smul
#print axioms BGT.Gap.Power.Ratio.mean_smul
#check BGT.Gap.Power.Ratio.mean_step
#print axioms BGT.Gap.Power.Ratio.mean_step
#check BGT.Gap.Power.Ratio.unit_en
#print axioms BGT.Gap.Power.Ratio.unit_en
#check BGT.Gap.Power.Ratio.Overlap.gain
#print axioms BGT.Gap.Power.Ratio.Overlap.gain
#check BGT.Gap.Power.Ratio.Overlap.normalized
#print axioms BGT.Gap.Power.Ratio.Overlap.normalized
#check BGT.Gap.Power.Ratio.double_loss
#print axioms BGT.Gap.Power.Ratio.double_loss
#check BGT.Gap.Power.Ratio.loss
#print axioms BGT.Gap.Power.Ratio.loss
#check BGT.Gap.Power.Ratio.neg_direction
#print axioms BGT.Gap.Power.Ratio.neg_direction
#check BGT.Gap.Power.Ratio.penalty_nonneg
#print axioms BGT.Gap.Power.Ratio.penalty_nonneg
#check BGT.Gap.Power.Ratio.test_budget
#print axioms BGT.Gap.Power.Ratio.test_budget
#check BGT.Gap.Power.Ratio.Overlap.read_pair
#print axioms BGT.Gap.Power.Ratio.Overlap.read_pair
#check BGT.Gap.Power.Ratio.Overlap.rectangle
#print axioms BGT.Gap.Power.Ratio.Overlap.rectangle
#check BGT.Gap.Power.Ratio.avg_abs
#print axioms BGT.Gap.Power.Ratio.avg_abs
#check BGT.Gap.Power.Ratio.penalty_dot
#print axioms BGT.Gap.Power.Ratio.penalty_dot
#check BGT.Gap.Power.Ratio.differ
#print axioms BGT.Gap.Power.Ratio.differ
#check BGT.Gap.Power.Ratio.left_mean
#print axioms BGT.Gap.Power.Ratio.left_mean
#check BGT.Gap.Power.Ratio.place
#print axioms BGT.Gap.Power.Ratio.place
#check BGT.Gap.Power.Ratio.read
#print axioms BGT.Gap.Power.Ratio.read
#check BGT.Gap.Power.Ratio.read_diff
#print axioms BGT.Gap.Power.Ratio.read_diff
#check BGT.Gap.Power.Ratio.Averaged.gather
#print axioms BGT.Gap.Power.Ratio.Averaged.gather
#check BGT.Gap.Power.Ratio.Averaged.seen
#print axioms BGT.Gap.Power.Ratio.Averaged.seen
#check BGT.Gap.Power.Ratio.product_test
#print axioms BGT.Gap.Power.Ratio.product_test
#check BGT.Gap.Power.Ratio.shifted_avg
#print axioms BGT.Gap.Power.Ratio.shifted_avg
#check BGT.Gap.Power.Ratio.step_bound
#print axioms BGT.Gap.Power.Ratio.step_bound
#check BGT.Gap.Power.Ratio.Averaged.peak_score
#print axioms BGT.Gap.Power.Ratio.Averaged.peak_score
#check BGT.Gap.Power.Ratio.Averaged.bulk
#print axioms BGT.Gap.Power.Ratio.Averaged.bulk
#check BGT.Gap.Power.Ratio.Averaged.relative_trace
#print axioms BGT.Gap.Power.Ratio.Averaged.relative_trace
#check BGT.Gap.Power.Ratio.residual_pair
#print axioms BGT.Gap.Power.Ratio.residual_pair
#check BGT.Gap.Power.Ratio.residual_power
#print axioms BGT.Gap.Power.Ratio.residual_power
#check BGT.Gap.Power.Ratio.bracket_back
#print axioms BGT.Gap.Power.Ratio.bracket_back
#check BGT.Gap.Power.Ratio.bracket_in
#print axioms BGT.Gap.Power.Ratio.bracket_in
#check BGT.Gap.Power.Ratio.join_alpha
#print axioms BGT.Gap.Power.Ratio.join_alpha
#check BGT.Gap.Power.Ratio.spin_join
#print axioms BGT.Gap.Power.Ratio.spin_join
#check BGT.Gap.Power.Ratio.thick_normal
#print axioms BGT.Gap.Power.Ratio.thick_normal
#check BGT.Gap.Power.Ratio.Padded.derived
#print axioms BGT.Gap.Power.Ratio.Padded.derived
#check BGT.Gap.Power.Ratio.Padded.descend
#print axioms BGT.Gap.Power.Ratio.Padded.descend
#check BGT.Gap.Power.Ratio.Padded.full
#print axioms BGT.Gap.Power.Ratio.Padded.full
#check BGT.Gap.Power.Ratio.Padded.initial
#print axioms BGT.Gap.Power.Ratio.Padded.initial
#check BGT.Gap.Power.Ratio.Padded.level
#print axioms BGT.Gap.Power.Ratio.Padded.level
#check BGT.Gap.Power.Ratio.Padded.lift
#print axioms BGT.Gap.Power.Ratio.Padded.lift
#check BGT.Gap.Power.Ratio.Padded.pad
#print axioms BGT.Gap.Power.Ratio.Padded.pad
#check BGT.Gap.Power.Ratio.Padded.steady
#print axioms BGT.Gap.Power.Ratio.Padded.steady
#check BGT.Gap.Power.Ratio.cell
#print axioms BGT.Gap.Power.Ratio.cell
#check BGT.Gap.Power.Ratio.differences
#print axioms BGT.Gap.Power.Ratio.differences
#check BGT.Gap.Power.Ratio.log_dense
#print axioms BGT.Gap.Power.Ratio.log_dense
#check BGT.Gap.Power.Ratio.log_dense_power
#print axioms BGT.Gap.Power.Ratio.log_dense_power
#check BGT.Gap.Power.Ratio.log_image
#print axioms BGT.Gap.Power.Ratio.log_image
#check BGT.Gap.Power.Ratio.log_power
#print axioms BGT.Gap.Power.Ratio.log_power
#check BGT.Gap.Power.Ratio.power_sub
#print axioms BGT.Gap.Power.Ratio.power_sub
#check BGT.Gap.Power.Ratio.small_cover
#print axioms BGT.Gap.Power.Ratio.small_cover
#check BGT.Gap.Power.Ratio.small_shift
#print axioms BGT.Gap.Power.Ratio.small_shift
#check BGT.Gap.Power.Ratio.small_square
#print axioms BGT.Gap.Power.Ratio.small_square
#check BGT.Gap.Power.Ratio.by_two
#print axioms BGT.Gap.Power.Ratio.by_two
#check BGT.Gap.Power.Ratio.rel_nn
#print axioms BGT.Gap.Power.Ratio.rel_nn
#check BGT.Gap.Power.Ratio.eventually_ready
#print axioms BGT.Gap.Power.Ratio.eventually_ready
#check BGT.Gap.Power.Ratio.witness_eq
#print axioms BGT.Gap.Power.Ratio.witness_eq
#check BGT.Gap.Power.Ratio.witness_lt
#print axioms BGT.Gap.Power.Ratio.witness_lt
#check BGT.Gap.Power.Ratio.trim
#print axioms BGT.Gap.Power.Ratio.trim
#check BGT.Gap.Power.Ratio.full_of_uniform
#print axioms BGT.Gap.Power.Ratio.full_of_uniform
#check BGT.Gap.Power.Ratio.large_conclusion
#print axioms BGT.Gap.Power.Ratio.large_conclusion
#check BGT.Gap.Power.Ratio.Full.result
#print axioms BGT.Gap.Power.Ratio.Full.result
#check BGT.Gap.Power.Ratio.model_ratio
#print axioms BGT.Gap.Power.Ratio.model_ratio
#check BGT.Gap.Power.Ratio.push_powers
#print axioms BGT.Gap.Power.Ratio.push_powers
#check BGT.Gap.Power.Ratio.push_virtual
#print axioms BGT.Gap.Power.Ratio.push_virtual
#check BGT.Gap.Power.Ratio.Full.certificate
#print axioms BGT.Gap.Power.Ratio.Full.certificate
#check BGT.Gap.Power.Ratio.certified_upto
#print axioms BGT.Gap.Power.Ratio.certified_upto
#check BGT.Gap.Power.Ratio.exists_complete
#print axioms BGT.Gap.Power.Ratio.exists_complete
#check BGT.Gap.Power.Ratio.Meets.double
#print axioms BGT.Gap.Power.Ratio.Meets.double
#check BGT.Gap.Power.Ratio.Meets.lift
#print axioms BGT.Gap.Power.Ratio.Meets.lift
#check BGT.Gap.Power.Ratio.Meets.overlap
#print axioms BGT.Gap.Power.Ratio.Meets.overlap
#check BGT.Gap.Power.Ratio.Meets.shift
#print axioms BGT.Gap.Power.Ratio.Meets.shift
#check BGT.Gap.Power.Ratio.missing_letter
#print axioms BGT.Gap.Power.Ratio.missing_letter
#check BGT.Gap.Power.Ratio.Counted.step
#print axioms BGT.Gap.Power.Ratio.Counted.step
#check BGT.Gap.Power.Ratio.same_cover
#print axioms BGT.Gap.Power.Ratio.same_cover
#check BGT.Gap.Power.Ratio.order_long
#print axioms BGT.Gap.Power.Ratio.order_long
#check BGT.Gap.Power.Ratio.order_parameters
#print axioms BGT.Gap.Power.Ratio.order_parameters
#check BGT.Gap.Power.Ratio.OrderRange.bounds
#print axioms BGT.Gap.Power.Ratio.OrderRange.bounds
#check BGT.Gap.Power.Ratio.OrderRange.tenth_power
#print axioms BGT.Gap.Power.Ratio.OrderRange.tenth_power
#check BGT.Gap.Power.Ratio.Full.returns
#print axioms BGT.Gap.Power.Ratio.Full.returns
#check BGT.Gap.Power.Ratio.Full.complete
#print axioms BGT.Gap.Power.Ratio.Full.complete
#check BGT.Gap.Power.Ratio.gen_ball
#print axioms BGT.Gap.Power.Ratio.gen_ball
#check BGT.Gap.Power.Ratio.mark_ball
#print axioms BGT.Gap.Power.Ratio.mark_ball
#check BGT.Gap.Power.Ratio.remark_ball
#print axioms BGT.Gap.Power.Ratio.remark_ball
#check BGT.Gap.Power.Ratio.remark_ratio
#print axioms BGT.Gap.Power.Ratio.remark_ratio
#check BGT.Gap.Power.Rotations.Brief.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Brief.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Brief.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Brief.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Brisk.Deep.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Brisk.Deep.Sketch.no_design
#check BGT.Gap.Power.Rotations.Brisk.Deep.no_ready
#print axioms BGT.Gap.Power.Rotations.Brisk.Deep.no_ready
#check BGT.Gap.Power.Rotations.Brisk.Deep.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Brisk.Deep.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Brisk.Sketch.deep_select
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.deep_select
#check BGT.Gap.Power.Rotations.Brisk.Deep.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Brisk.Deep.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Brisk.Longer.no_ready
#print axioms BGT.Gap.Power.Rotations.Brisk.Longer.no_ready
#check BGT.Gap.Power.Rotations.Brisk.Longer.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Brisk.Longer.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Brisk.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Brisk.Longer.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Brisk.Longer.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Brisk.no_ready
#print axioms BGT.Gap.Power.Rotations.Brisk.no_ready
#check BGT.Gap.Power.Rotations.Brisk.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Brisk.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.no_design
#check BGT.Gap.Power.Rotations.Brisk.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Brisk.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.Brisk.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Brisk.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Brisk.rank_cost
#print axioms BGT.Gap.Power.Rotations.Brisk.rank_cost
#check BGT.Gap.Power.Rotations.Brisk.Longer.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Brisk.Longer.Sketch.no_design
#check BGT.Gap.Power.Rotations.Brisk.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Brisk.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Brisk.Sketch.nested_scale
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.nested_scale
#check BGT.Gap.Power.Rotations.Brisk.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Brisk.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Brisk.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Brisk.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Brisk.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Brisk.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Brisk.Sketch.ordinary_payment
#check BGT.Gap.Power.Rotations.Compact.Deep.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Compact.Deep.Sketch.no_design
#check BGT.Gap.Power.Rotations.Compact.Deep.no_ready
#print axioms BGT.Gap.Power.Rotations.Compact.Deep.no_ready
#check BGT.Gap.Power.Rotations.Compact.Deep.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Compact.Deep.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Compact.Sketch.deep_select
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.deep_select
#check BGT.Gap.Power.Rotations.Compact.Deep.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Compact.Deep.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Compact.Longer.no_ready
#print axioms BGT.Gap.Power.Rotations.Compact.Longer.no_ready
#check BGT.Gap.Power.Rotations.Compact.Longer.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Compact.Longer.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Compact.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Compact.Longer.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Compact.Longer.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Compact.no_ready
#print axioms BGT.Gap.Power.Rotations.Compact.no_ready
#check BGT.Gap.Power.Rotations.Compact.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Compact.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.no_design
#check BGT.Gap.Power.Rotations.Compact.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Compact.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.Compact.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Compact.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Compact.rank_cost
#print axioms BGT.Gap.Power.Rotations.Compact.rank_cost
#check BGT.Gap.Power.Rotations.Compact.Longer.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Compact.Longer.Sketch.no_design
#check BGT.Gap.Power.Rotations.Compact.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Compact.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Compact.Sketch.nested_scale
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.nested_scale
#check BGT.Gap.Power.Rotations.Compact.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Compact.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Compact.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Compact.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Compact.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Compact.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Compact.Sketch.ordinary_payment
#check BGT.Gap.Power.Rotations.Sketch.density_rescale
#print axioms BGT.Gap.Power.Rotations.Sketch.density_rescale
#check BGT.Gap.Power.Rotations.Sketch.density_threshold
#print axioms BGT.Gap.Power.Rotations.Sketch.density_threshold
#check BGT.Gap.Power.Rotations.Fine.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Fine.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.ordinary_payment
#check BGT.Gap.Power.Rotations.Fine.Longer.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Fine.Longer.Sketch.no_design
#check BGT.Gap.Power.Rotations.Fine.Longer.no_ready
#print axioms BGT.Gap.Power.Rotations.Fine.Longer.no_ready
#check BGT.Gap.Power.Rotations.Fine.Longer.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Fine.Longer.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Fine.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Fine.Longer.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Fine.Longer.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Fine.no_ready
#print axioms BGT.Gap.Power.Rotations.Fine.no_ready
#check BGT.Gap.Power.Rotations.Fine.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.no_design
#check BGT.Gap.Power.Rotations.Fine.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Fine.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Fine.Pilot.no_ready
#print axioms BGT.Gap.Power.Rotations.Fine.Pilot.no_ready
#check BGT.Gap.Power.Rotations.Fine.Pilot.rank_cost
#print axioms BGT.Gap.Power.Rotations.Fine.Pilot.rank_cost
#check BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Fine.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.Fine.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Fine.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Fine.rank_cost
#print axioms BGT.Gap.Power.Rotations.Fine.rank_cost
#check BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.no_design
#check BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Fine.Pilot.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Fine.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Fine.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Fine.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Fine.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Fine.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Fine.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Fine.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Sketch.initial_rescale
#print axioms BGT.Gap.Power.Rotations.Sketch.initial_rescale
#check BGT.Gap.Power.Rotations.Latest.Deep.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Latest.Deep.Sketch.no_design
#check BGT.Gap.Power.Rotations.Latest.Deep.no_ready
#print axioms BGT.Gap.Power.Rotations.Latest.Deep.no_ready
#check BGT.Gap.Power.Rotations.Latest.Deep.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Latest.Deep.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Latest.Sketch.deep_select
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.deep_select
#check BGT.Gap.Power.Rotations.Latest.Deep.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Latest.Deep.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Latest.Longer.no_ready
#print axioms BGT.Gap.Power.Rotations.Latest.Longer.no_ready
#check BGT.Gap.Power.Rotations.Latest.Longer.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Latest.Longer.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Latest.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Latest.Longer.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Latest.Longer.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Latest.no_ready
#print axioms BGT.Gap.Power.Rotations.Latest.no_ready
#check BGT.Gap.Power.Rotations.Latest.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Latest.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.no_design
#check BGT.Gap.Power.Rotations.Latest.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Latest.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.Latest.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Latest.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Latest.rank_cost
#print axioms BGT.Gap.Power.Rotations.Latest.rank_cost
#check BGT.Gap.Power.Rotations.Latest.Longer.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Latest.Longer.Sketch.no_design
#check BGT.Gap.Power.Rotations.Latest.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Latest.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Latest.Sketch.nested_scale
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.nested_scale
#check BGT.Gap.Power.Rotations.Latest.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Latest.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Latest.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Latest.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Latest.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Latest.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Latest.Sketch.ordinary_payment
#check BGT.Gap.Power.Rotations.Narrow.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Narrow.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Narrow.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Narrow.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.NearDeep.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.NearDeep.Sketch.no_design
#check BGT.Gap.Power.Rotations.NearDeep.no_ready
#print axioms BGT.Gap.Power.Rotations.NearDeep.no_ready
#check BGT.Gap.Power.Rotations.NearDeep.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.NearDeep.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.NearDeep.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.NearDeep.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.NearLast.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.NearLast.Sketch.no_design
#check BGT.Gap.Power.Rotations.NearLast.no_ready
#print axioms BGT.Gap.Power.Rotations.NearLast.no_ready
#check BGT.Gap.Power.Rotations.NearLast.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.NearLast.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.NearLast.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.NearLast.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.NearLong.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.NearLong.Sketch.no_design
#check BGT.Gap.Power.Rotations.NearLong.no_ready
#print axioms BGT.Gap.Power.Rotations.NearLong.no_ready
#check BGT.Gap.Power.Rotations.NearLong.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.NearLong.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.NearLong.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.NearLong.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.NearNext.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.NearNext.Sketch.no_design
#check BGT.Gap.Power.Rotations.NearNext.no_ready
#print axioms BGT.Gap.Power.Rotations.NearNext.no_ready
#check BGT.Gap.Power.Rotations.NearNext.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.NearNext.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.NearNext.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.NearNext.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Quick.Deep.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Quick.Deep.Sketch.no_design
#check BGT.Gap.Power.Rotations.Quick.Deep.no_ready
#print axioms BGT.Gap.Power.Rotations.Quick.Deep.no_ready
#check BGT.Gap.Power.Rotations.Quick.Deep.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Quick.Deep.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Quick.Sketch.deep_select
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.deep_select
#check BGT.Gap.Power.Rotations.Quick.Deep.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Quick.Deep.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Quick.Longer.no_ready
#print axioms BGT.Gap.Power.Rotations.Quick.Longer.no_ready
#check BGT.Gap.Power.Rotations.Quick.Longer.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Quick.Longer.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Quick.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Quick.Longer.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Quick.Longer.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Quick.no_ready
#print axioms BGT.Gap.Power.Rotations.Quick.no_ready
#check BGT.Gap.Power.Rotations.Quick.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Quick.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.no_design
#check BGT.Gap.Power.Rotations.Quick.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Quick.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.Quick.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Quick.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Quick.rank_cost
#print axioms BGT.Gap.Power.Rotations.Quick.rank_cost
#check BGT.Gap.Power.Rotations.Quick.Longer.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Quick.Longer.Sketch.no_design
#check BGT.Gap.Power.Rotations.Quick.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Quick.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Quick.Sketch.nested_scale
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.nested_scale
#check BGT.Gap.Power.Rotations.Quick.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Quick.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Quick.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Quick.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Quick.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Quick.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Quick.Sketch.ordinary_payment
#check BGT.Gap.Power.Rotations.Shifted.Deep.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Shifted.Deep.Sketch.no_design
#check BGT.Gap.Power.Rotations.Shifted.Deep.no_ready
#print axioms BGT.Gap.Power.Rotations.Shifted.Deep.no_ready
#check BGT.Gap.Power.Rotations.Shifted.Deep.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Shifted.Deep.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Shifted.Sketch.deep_select
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.deep_select
#check BGT.Gap.Power.Rotations.Shifted.Deep.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Shifted.Deep.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Shifted.LastPass.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Shifted.LastPass.Sketch.no_design
#check BGT.Gap.Power.Rotations.Shifted.LastPass.no_ready
#print axioms BGT.Gap.Power.Rotations.Shifted.LastPass.no_ready
#check BGT.Gap.Power.Rotations.Shifted.LastPass.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Shifted.LastPass.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Shifted.Sketch.last_pass_select
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.last_pass_select
#check BGT.Gap.Power.Rotations.Shifted.LastPass.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Shifted.LastPass.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Shifted.Longer.no_ready
#print axioms BGT.Gap.Power.Rotations.Shifted.Longer.no_ready
#check BGT.Gap.Power.Rotations.Shifted.Longer.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Shifted.Longer.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Shifted.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Shifted.Longer.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Shifted.Longer.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Shifted.no_ready
#print axioms BGT.Gap.Power.Rotations.Shifted.no_ready
#check BGT.Gap.Power.Rotations.Shifted.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Shifted.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.no_design
#check BGT.Gap.Power.Rotations.Shifted.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Shifted.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.Shifted.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Shifted.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Shifted.rank_cost
#print axioms BGT.Gap.Power.Rotations.Shifted.rank_cost
#check BGT.Gap.Power.Rotations.Shifted.Longer.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Shifted.Longer.Sketch.no_design
#check BGT.Gap.Power.Rotations.Shifted.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Shifted.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Shifted.Sketch.nested_scale
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.nested_scale
#check BGT.Gap.Power.Rotations.Shifted.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Shifted.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Shifted.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Shifted.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Shifted.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.ordinary_payment
#check BGT.Gap.Power.Rotations.Shifted.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Shifted.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Succinct.Deep.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Succinct.Deep.Sketch.no_design
#check BGT.Gap.Power.Rotations.Succinct.Deep.no_ready
#print axioms BGT.Gap.Power.Rotations.Succinct.Deep.no_ready
#check BGT.Gap.Power.Rotations.Succinct.Deep.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Succinct.Deep.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Succinct.Sketch.deep_select
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.deep_select
#check BGT.Gap.Power.Rotations.Succinct.Deep.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Succinct.Deep.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Succinct.LastPass.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Succinct.LastPass.Sketch.no_design
#check BGT.Gap.Power.Rotations.Succinct.LastPass.no_ready
#print axioms BGT.Gap.Power.Rotations.Succinct.LastPass.no_ready
#check BGT.Gap.Power.Rotations.Succinct.LastPass.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Succinct.LastPass.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Succinct.Sketch.last_pass_select
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.last_pass_select
#check BGT.Gap.Power.Rotations.Succinct.LastPass.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Succinct.LastPass.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Succinct.Longer.no_ready
#print axioms BGT.Gap.Power.Rotations.Succinct.Longer.no_ready
#check BGT.Gap.Power.Rotations.Succinct.Longer.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Succinct.Longer.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Succinct.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Succinct.Longer.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Succinct.Longer.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Succinct.no_ready
#print axioms BGT.Gap.Power.Rotations.Succinct.no_ready
#check BGT.Gap.Power.Rotations.Succinct.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Succinct.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.no_design
#check BGT.Gap.Power.Rotations.Succinct.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Succinct.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Succinct.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.ordinary_payment
#check BGT.Gap.Power.Rotations.Succinct.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.Succinct.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Succinct.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Succinct.rank_cost
#print axioms BGT.Gap.Power.Rotations.Succinct.rank_cost
#check BGT.Gap.Power.Rotations.Succinct.Longer.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Succinct.Longer.Sketch.no_design
#check BGT.Gap.Power.Rotations.Succinct.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Succinct.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Succinct.Sketch.nested_scale
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.nested_scale
#check BGT.Gap.Power.Rotations.Succinct.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Succinct.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Succinct.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Succinct.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Succinct.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Swift.Deep.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Swift.Deep.Sketch.no_design
#check BGT.Gap.Power.Rotations.Swift.Deep.no_ready
#print axioms BGT.Gap.Power.Rotations.Swift.Deep.no_ready
#check BGT.Gap.Power.Rotations.Swift.Deep.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Swift.Deep.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Swift.Sketch.deep_select
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.deep_select
#check BGT.Gap.Power.Rotations.Swift.Deep.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Swift.Deep.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Swift.Longer.no_ready
#print axioms BGT.Gap.Power.Rotations.Swift.Longer.no_ready
#check BGT.Gap.Power.Rotations.Swift.Longer.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Swift.Longer.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Swift.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Swift.Longer.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Swift.Longer.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Swift.no_ready
#print axioms BGT.Gap.Power.Rotations.Swift.no_ready
#check BGT.Gap.Power.Rotations.Swift.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Swift.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.no_design
#check BGT.Gap.Power.Rotations.Swift.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Swift.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.Swift.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Swift.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Swift.rank_cost
#print axioms BGT.Gap.Power.Rotations.Swift.rank_cost
#check BGT.Gap.Power.Rotations.Swift.Longer.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Swift.Longer.Sketch.no_design
#check BGT.Gap.Power.Rotations.Swift.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Swift.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Swift.Sketch.nested_scale
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.nested_scale
#check BGT.Gap.Power.Rotations.Swift.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Swift.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Swift.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Swift.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Swift.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Swift.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Swift.Sketch.ordinary_payment
#check BGT.Gap.Power.Rotations.Thin.Sketch.early_payment
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.early_payment
#check BGT.Gap.Power.Rotations.Thin.Sketch.ordinary_payment
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.ordinary_payment
#check BGT.Gap.Power.Rotations.Thin.Longer.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Thin.Longer.Sketch.no_design
#check BGT.Gap.Power.Rotations.Thin.Longer.no_ready
#print axioms BGT.Gap.Power.Rotations.Thin.Longer.no_ready
#check BGT.Gap.Power.Rotations.Thin.Longer.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Thin.Longer.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Thin.Sketch.longer_select
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.longer_select
#check BGT.Gap.Power.Rotations.Thin.Longer.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Thin.Longer.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Thin.no_ready
#print axioms BGT.Gap.Power.Rotations.Thin.no_ready
#check BGT.Gap.Power.Rotations.Thin.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.no_design
#check BGT.Gap.Power.Rotations.Thin.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.Thin.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Thin.Pilot.no_ready
#print axioms BGT.Gap.Power.Rotations.Thin.Pilot.no_ready
#check BGT.Gap.Power.Rotations.Thin.Pilot.rank_cost
#print axioms BGT.Gap.Power.Rotations.Thin.Pilot.rank_cost
#check BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.opening_angle_bound
#print axioms BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.opening_angle_bound
#check BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.Thin.Sketch.convex_packing
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.convex_packing
#check BGT.Gap.Power.Rotations.Thin.Sketch.rank_floor
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.rank_floor
#check BGT.Gap.Power.Rotations.Thin.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Thin.rank_cost
#print axioms BGT.Gap.Power.Rotations.Thin.rank_cost
#check BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.no_design
#print axioms BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.no_design
#check BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.projected_packing
#print axioms BGT.Gap.Power.Rotations.Thin.Pilot.Sketch.projected_packing
#check BGT.Gap.Power.Rotations.Thin.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Thin.Sketch.fast_fee
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.fast_fee
#check BGT.Gap.Power.Rotations.Thin.Sketch.first_fee
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.first_fee
#check BGT.Gap.Power.Rotations.Thin.Sketch.pilot_payment
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.pilot_payment
#check BGT.Gap.Power.Rotations.Thin.Sketch.second_fee
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.second_fee
#check BGT.Gap.Power.Rotations.Thin.Sketch.two_ascents
#print axioms BGT.Gap.Power.Rotations.Thin.Sketch.two_ascents
#check BGT.Gap.Power.Rotations.TightEnd.Sketch.uniform_packing
#print axioms BGT.Gap.Power.Rotations.TightEnd.Sketch.uniform_packing
#check BGT.Gap.Power.Rotations.TightEnd.Sketch.pilot_scale
#print axioms BGT.Gap.Power.Rotations.TightEnd.Sketch.pilot_scale
#check BGT.Gap.Power.Rotations.Brief.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Brief.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Closing.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Closing.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Faster.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Faster.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Narrow.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Narrow.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Pace.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Pace.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.Shorter.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.Shorter.Sketch.rank_scale
#check BGT.Gap.Power.Rotations.TightEnd.Sketch.rank_scale
#print axioms BGT.Gap.Power.Rotations.TightEnd.Sketch.rank_scale

/- Additional checks for the proof above the cubic threshold. -/
#check BGT.Gap.Power.Rotations.Front.Bounded.fine
#print axioms BGT.Gap.Power.Rotations.Front.Bounded.fine
#check BGT.Gap.Power.Rotations.Front.projected_price
#print axioms BGT.Gap.Power.Rotations.Front.projected_price
#check BGT.Gap.Power.Rotations.Front.corner_price
#print axioms BGT.Gap.Power.Rotations.Front.corner_price
#check BGT.Gap.Power.Rotations.Front.economy
#print axioms BGT.Gap.Power.Rotations.Front.economy
#check BGT.Gap.Power.Rotations.Front.Case.large
#print axioms BGT.Gap.Power.Rotations.Front.Case.large
#check BGT.Gap.Power.Rotations.Front.Trouble.reduced
#print axioms BGT.Gap.Power.Rotations.Front.Trouble.reduced
#check BGT.Gap.Power.Rotations.Front.Plan.opening
#print axioms BGT.Gap.Power.Rotations.Front.Plan.opening
#check BGT.Gap.Power.Rotations.Front.previous_plan
#print axioms BGT.Gap.Power.Rotations.Front.previous_plan
#check BGT.Gap.Power.Rotations.Front.second_plan
#print axioms BGT.Gap.Power.Rotations.Front.second_plan
#check BGT.Gap.Power.Rotations.Front.plan_comparison
#print axioms BGT.Gap.Power.Rotations.Front.plan_comparison
#check BGT.Gap.Power.Rotations.Front.pair_mul
#print axioms BGT.Gap.Power.Rotations.Front.pair_mul
#check BGT.Gap.Power.Rotations.Front.Model.actions
#print axioms BGT.Gap.Power.Rotations.Front.Model.actions
#check BGT.Gap.Power.Rotations.Front.Model.detect
#print axioms BGT.Gap.Power.Rotations.Front.Model.detect
#check BGT.Gap.Power.Rotations.Front.Leaves.merge
#print axioms BGT.Gap.Power.Rotations.Front.Leaves.merge
#check BGT.Gap.Power.Rotations.Front.freeze
#print axioms BGT.Gap.Power.Rotations.Front.freeze
#check BGT.Gap.Power.Rotations.Front.cascade
#print axioms BGT.Gap.Power.Rotations.Front.cascade
#check BGT.Gap.Power.Rotations.Front.dichotomy
#print axioms BGT.Gap.Power.Rotations.Front.dichotomy
#check BGT.Gap.Power.Rotations.Front.Narrow.gap
#print axioms BGT.Gap.Power.Rotations.Front.Narrow.gap
#check BGT.Gap.Power.Rotations.Front.Case.shadow
#print axioms BGT.Gap.Power.Rotations.Front.Case.shadow
#check BGT.Gap.Power.Rotations.Front.Approx.admits
#print axioms BGT.Gap.Power.Rotations.Front.Approx.admits
#check BGT.Gap.Power.Rotations.Front.Model.cluster_limit
#print axioms BGT.Gap.Power.Rotations.Front.Model.cluster_limit
#check BGT.Gap.Power.Rotations.Front.Grid.exclude
#print axioms BGT.Gap.Power.Rotations.Front.Grid.exclude
#check BGT.Gap.Power.Rotations.Front.Grid.forbid
#print axioms BGT.Gap.Power.Rotations.Front.Grid.forbid
#check BGT.Gap.Power.Rotations.Front.Grid.no_leaves
#print axioms BGT.Gap.Power.Rotations.Front.Grid.no_leaves
#check BGT.Gap.Power.Rotations.Front.Grid.find
#print axioms BGT.Gap.Power.Rotations.Front.Grid.find
#check BGT.Gap.Power.Rotations.Front.previous_window
#print axioms BGT.Gap.Power.Rotations.Front.previous_window
#check BGT.Gap.Power.Rotations.Front.second_window
#print axioms BGT.Gap.Power.Rotations.Front.second_window
#check BGT.Gap.Power.Rotations.Front.Prior.proportional
#print axioms BGT.Gap.Power.Rotations.Front.Prior.proportional
#check BGT.Gap.Power.Rotations.Front.build_grid
#print axioms BGT.Gap.Power.Rotations.Front.build_grid
#check BGT.Gap.Power.Rotations.Front.max_error
#print axioms BGT.Gap.Power.Rotations.Front.max_error
#check BGT.Gap.Power.Rotations.Front.margins
#print axioms BGT.Gap.Power.Rotations.Front.margins
#check BGT.Gap.Power.Rotations.Front.Case.select
#print axioms BGT.Gap.Power.Rotations.Front.Case.select
#check BGT.Gap.Power.Rotations.Front.Case.core
#print axioms BGT.Gap.Power.Rotations.Front.Case.core
#check BGT.Gap.Power.Rotations.Front.Plan.bottleneck
#print axioms BGT.Gap.Power.Rotations.Front.Plan.bottleneck
#check BGT.Gap.Power.Rotations.Front.previous_reduction
#print axioms BGT.Gap.Power.Rotations.Front.previous_reduction
#check BGT.Gap.Power.Rotations.Front.second_reduction
#print axioms BGT.Gap.Power.Rotations.Front.second_reduction
#check BGT.Gap.Power.Rotations.Front.Model.represent
#print axioms BGT.Gap.Power.Rotations.Front.Model.represent
#check BGT.Gap.Power.Rotations.Front.Capped.both
#print axioms BGT.Gap.Power.Rotations.Front.Capped.both
#check BGT.Gap.Power.Rotations.Front.Controlled.merge
#print axioms BGT.Gap.Power.Rotations.Front.Controlled.merge
#check BGT.Gap.Power.Rotations.Front.Force
#print axioms BGT.Gap.Power.Rotations.Front.Force
#check BGT.Gap.Power.Rotations.Front.charge_all
#print axioms BGT.Gap.Power.Rotations.Front.charge_all
#check BGT.Gap.Power.Rotations.Front.test_all
#print axioms BGT.Gap.Power.Rotations.Front.test_all
#check BGT.Gap.Power.Rotations.Front.Capped.count
#print axioms BGT.Gap.Power.Rotations.Front.Capped.count
#check BGT.Gap.Power.Rotations.Front.Model.count_marked
#print axioms BGT.Gap.Power.Rotations.Front.Model.count_marked
#check BGT.Gap.Power.Rotations.Front.Grid.exclude_part
#print axioms BGT.Gap.Power.Rotations.Front.Grid.exclude_part
#check BGT.Gap.Power.Rotations.Front.Grid.forbid_part
#print axioms BGT.Gap.Power.Rotations.Front.Grid.forbid_part
#check BGT.Gap.Power.Rotations.Front.Grid.no_control
#print axioms BGT.Gap.Power.Rotations.Front.Grid.no_control
#check BGT.Gap.Power.Rotations.Front.Grid.find_hit
#print axioms BGT.Gap.Power.Rotations.Front.Grid.find_hit
#check BGT.Gap.Power.Rotations.Front.Base.total_part
#print axioms BGT.Gap.Power.Rotations.Front.Base.total_part
#check BGT.Gap.Power.Rotations.Front.Case.choose_block
#print axioms BGT.Gap.Power.Rotations.Front.Case.choose_block
#check BGT.Gap.Power.Rotations.Front.Case.rich
#print axioms BGT.Gap.Power.Rotations.Front.Case.rich
#check BGT.Gap.Power.Rotations.Front.Plan.obstacle
#print axioms BGT.Gap.Power.Rotations.Front.Plan.obstacle
#check BGT.Gap.Power.Rotations.Front.previous_obstacle
#print axioms BGT.Gap.Power.Rotations.Front.previous_obstacle
#check BGT.Gap.Power.Rotations.Front.second_obstacle
#print axioms BGT.Gap.Power.Rotations.Front.second_obstacle
#check BGT.Gap.Power.Rotations.Front.uncapped
#print axioms BGT.Gap.Power.Rotations.Front.uncapped
#check BGT.Gap.Power.Rotations.Front.Approx.word
#print axioms BGT.Gap.Power.Rotations.Front.Approx.word
#check BGT.Gap.Power.Rotations.Front.Force.two
#print axioms BGT.Gap.Power.Rotations.Front.Force.two
#check BGT.Gap.Power.Rotations.Front.Force.quiet
#print axioms BGT.Gap.Power.Rotations.Front.Force.quiet
#check BGT.Gap.Power.Rotations.Front.Force.near_corner
#print axioms BGT.Gap.Power.Rotations.Front.Force.near_corner
#check BGT.Gap.Power.Rotations.Front.Force.tracked
#print axioms BGT.Gap.Power.Rotations.Front.Force.tracked
#check BGT.Gap.Power.Rotations.Front.track_relatives
#print axioms BGT.Gap.Power.Rotations.Front.track_relatives
#check BGT.Gap.Power.Rotations.Front.Quiet.moves
#print axioms BGT.Gap.Power.Rotations.Front.Quiet.moves
#check BGT.Gap.Power.Rotations.Front.track_packed
#print axioms BGT.Gap.Power.Rotations.Front.track_packed
#check BGT.Gap.Power.Rotations.Front.inner_displacement
#print axioms BGT.Gap.Power.Rotations.Front.inner_displacement
#check BGT.Gap.Power.Rotations.Front.Force.constrained
#print axioms BGT.Gap.Power.Rotations.Front.Force.constrained
#check BGT.Gap.Power.Rotations.Front.Grid.direct
#print axioms BGT.Gap.Power.Rotations.Front.Grid.direct
#check BGT.Gap.Power.Rotations.Front.next_profile
#print axioms BGT.Gap.Power.Rotations.Front.next_profile
#check BGT.Gap.Power.Rotations.Front.Base.endpt_p
#print axioms BGT.Gap.Power.Rotations.Front.Base.endpt_p
#check BGT.Gap.Power.Rotations.Front.Base.total_part_p
#print axioms BGT.Gap.Power.Rotations.Front.Base.total_part_p
#check BGT.Gap.Power.Rotations.Front.Prior.proportional_p
#print axioms BGT.Gap.Power.Rotations.Front.Prior.proportional_p
#check BGT.Gap.Power.Rotations.Front.build_grid_p
#print axioms BGT.Gap.Power.Rotations.Front.build_grid_p
#check BGT.Gap.Power.Rotations.Front.max_error_p
#print axioms BGT.Gap.Power.Rotations.Front.max_error_p
#check BGT.Gap.Power.Rotations.Front.margins_p
#print axioms BGT.Gap.Power.Rotations.Front.margins_p
#check BGT.Gap.Power.Rotations.Front.Case.choose_block_p
#print axioms BGT.Gap.Power.Rotations.Front.Case.choose_block_p
#check BGT.Gap.Power.Rotations.Front.Earlier.cap
#print axioms BGT.Gap.Power.Rotations.Front.Earlier.cap
#check BGT.Gap.Power.Rotations.Front.Case.stage
#print axioms BGT.Gap.Power.Rotations.Front.Case.stage
#check BGT.Gap.Power.Rotations.Front.next_15
#print axioms BGT.Gap.Power.Rotations.Front.next_15
#check BGT.Gap.Power.Rotations.Front.price_labels
#print axioms BGT.Gap.Power.Rotations.Front.price_labels
#check BGT.Gap.Power.Rotations.Front.Resists.stable
#print axioms BGT.Gap.Power.Rotations.Front.Resists.stable
#check BGT.Gap.Power.Rotations.Front.Stage.powers
#print axioms BGT.Gap.Power.Rotations.Front.Stage.powers
#check BGT.Gap.Power.Rotations.Front.Stage.scalar
#print axioms BGT.Gap.Power.Rotations.Front.Stage.scalar
#check BGT.Gap.Power.Rotations.Front.Chosen.size
#print axioms BGT.Gap.Power.Rotations.Front.Chosen.size
#check BGT.Gap.Power.Rotations.Front.Chosen.cells_all
#print axioms BGT.Gap.Power.Rotations.Front.Chosen.cells_all
#check BGT.Gap.Power.Rotations.Front.Chosen.family
#print axioms BGT.Gap.Power.Rotations.Front.Chosen.family
#check BGT.Gap.Power.Rotations.Front.field_capture
#print axioms BGT.Gap.Power.Rotations.Front.field_capture
#check BGT.Gap.Power.Rotations.Front.Chosen.quiet
#print axioms BGT.Gap.Power.Rotations.Front.Chosen.quiet
#check BGT.Gap.Power.Rotations.Front.Chosen.capture
#print axioms BGT.Gap.Power.Rotations.Front.Chosen.capture
#check BGT.Gap.Power.Rotations.Front.simultaneous
#print axioms BGT.Gap.Power.Rotations.Front.simultaneous
#check BGT.Gap.Power.Rotations.Front.Chosen.simultaneous
#print axioms BGT.Gap.Power.Rotations.Front.Chosen.simultaneous
#check BGT.Gap.Power.Rotations.Front.Chosen.lifted
#print axioms BGT.Gap.Power.Rotations.Front.Chosen.lifted
#check BGT.Gap.Power.Rotations.Front.reach_lower
#print axioms BGT.Gap.Power.Rotations.Front.reach_lower
#check BGT.Gap.Power.Rotations.Front.Chosen.long_fit
#print axioms BGT.Gap.Power.Rotations.Front.Chosen.long_fit
#check BGT.Gap.Power.Rotations.Front.Chosen.long_cover
#print axioms BGT.Gap.Power.Rotations.Front.Chosen.long_cover
#check BGT.Gap.Power.Rotations.Front.Chosen.residual
#print axioms BGT.Gap.Power.Rotations.Front.Chosen.residual
#check BGT.Gap.Power.Rotations.Front.Remains.scalar
#print axioms BGT.Gap.Power.Rotations.Front.Remains.scalar
#check BGT.Gap.Power.Rotations.Front.next_field
#print axioms BGT.Gap.Power.Rotations.Front.next_field
#check BGT.Gap.Power.Rotations.Front.rank_increment
#print axioms BGT.Gap.Power.Rotations.Front.rank_increment
#check BGT.Gap.Power.Rotations.Front.AlmostIn.rank_sum
#print axioms BGT.Gap.Power.Rotations.Front.AlmostIn.rank_sum
#check BGT.Gap.Power.Rotations.Front.AlmostIn.merge_rank
#print axioms BGT.Gap.Power.Rotations.Front.AlmostIn.merge_rank
#check BGT.Gap.Power.Rotations.Front.AlmostIn.merge_away
#print axioms BGT.Gap.Power.Rotations.Front.AlmostIn.merge_away
#check BGT.Gap.Power.Rotations.Front.AlmostIn.merge_capture
#print axioms BGT.Gap.Power.Rotations.Front.AlmostIn.merge_capture
#check BGT.Gap.Power.Rotations.Front.AlmostIn.extra_fixed
#print axioms BGT.Gap.Power.Rotations.Front.AlmostIn.extra_fixed
#check BGT.Gap.Power.Rotations.Front.AlmostIn.merge_fixed
#print axioms BGT.Gap.Power.Rotations.Front.AlmostIn.merge_fixed
#check BGT.Gap.Power.Rotations.Front.merge_field
#print axioms BGT.Gap.Power.Rotations.Front.merge_field
#check BGT.Gap.Power.Rotations.Front.select_window
#print axioms BGT.Gap.Power.Rotations.Front.select_window
#check BGT.Gap.Power.Rotations.Front.WindowAt.capture
#print axioms BGT.Gap.Power.Rotations.Front.WindowAt.capture
#check BGT.Gap.Power.Rotations.Front.Extension.residual_rank
#print axioms BGT.Gap.Power.Rotations.Front.Extension.residual_rank
#check BGT.Gap.Power.Rotations.Front.rank_width
#print axioms BGT.Gap.Power.Rotations.Front.rank_width
#check BGT.Gap.Power.Rotations.Front.rank_adjacent
#print axioms BGT.Gap.Power.Rotations.Front.rank_adjacent
#check BGT.Gap.Power.Rotations.Front.FieldData.rank_choice
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.rank_choice
#check BGT.Gap.Power.Rotations.Front.FieldData.rank_fixed
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.rank_fixed
#check BGT.Gap.Power.Rotations.Front.Selected.extension
#print axioms BGT.Gap.Power.Rotations.Front.Selected.extension
#check BGT.Gap.Power.Rotations.Front.Selected.additional
#print axioms BGT.Gap.Power.Rotations.Front.Selected.additional
#check BGT.Gap.Power.Rotations.Front.Selected.small
#print axioms BGT.Gap.Power.Rotations.Front.Selected.small
#check BGT.Gap.Power.Rotations.Front.support_cut
#print axioms BGT.Gap.Power.Rotations.Front.support_cut
#check BGT.Gap.Power.Rotations.Front.gram_projection
#print axioms BGT.Gap.Power.Rotations.Front.gram_projection
#check BGT.Gap.Power.Rotations.Front.residual_cut
#print axioms BGT.Gap.Power.Rotations.Front.residual_cut
#check BGT.Gap.Power.Rotations.Front.FieldData.test_room
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.test_room
#check BGT.Gap.Power.Rotations.Front.Selected.rank_error
#print axioms BGT.Gap.Power.Rotations.Front.Selected.rank_error
#check BGT.Gap.Power.Rotations.Front.Selected.scalar
#print axioms BGT.Gap.Power.Rotations.Front.Selected.scalar
#check BGT.Gap.Power.Rotations.Front.scalar_small
#print axioms BGT.Gap.Power.Rotations.Front.scalar_small
#check BGT.Gap.Power.Rotations.Front.harmonic_rank
#print axioms BGT.Gap.Power.Rotations.Front.harmonic_rank
#check BGT.Gap.Power.Rotations.Front.Selected.harmonic
#print axioms BGT.Gap.Power.Rotations.Front.Selected.harmonic
#check BGT.Gap.Power.Rotations.Front.shrink_record
#print axioms BGT.Gap.Power.Rotations.Front.shrink_record
#check BGT.Gap.Power.Rotations.Front.fix_matrix
#print axioms BGT.Gap.Power.Rotations.Front.fix_matrix
#check BGT.Gap.Power.Rotations.Front.Selected.matrix_space
#print axioms BGT.Gap.Power.Rotations.Front.Selected.matrix_space
#check BGT.Gap.Power.Rotations.Front.crossed
#print axioms BGT.Gap.Power.Rotations.Front.crossed
#check BGT.Gap.Power.Rotations.Front.potential_step
#print axioms BGT.Gap.Power.Rotations.Front.potential_step
#check BGT.Gap.Power.Rotations.Front.fourth_sum_shift
#print axioms BGT.Gap.Power.Rotations.Front.fourth_sum_shift
#check BGT.Gap.Power.Rotations.Front.fourth_sum
#print axioms BGT.Gap.Power.Rotations.Front.fourth_sum
#check BGT.Gap.Power.Rotations.Front.gram_sum
#print axioms BGT.Gap.Power.Rotations.Front.gram_sum
#check BGT.Gap.Power.Rotations.Front.ApproxRank.quadratic
#print axioms BGT.Gap.Power.Rotations.Front.ApproxRank.quadratic
#check BGT.Gap.Power.Rotations.Front.ApproxRank.shrink
#print axioms BGT.Gap.Power.Rotations.Front.ApproxRank.shrink
#check BGT.Gap.Power.Rotations.Front.rank_all
#print axioms BGT.Gap.Power.Rotations.Front.rank_all
#check BGT.Gap.Power.Rotations.Front.rank_line
#print axioms BGT.Gap.Power.Rotations.Front.rank_line
#check BGT.Gap.Power.Rotations.Front.rank_mass
#print axioms BGT.Gap.Power.Rotations.Front.rank_mass
#check BGT.Gap.Power.Rotations.Front.fourth_mass
#print axioms BGT.Gap.Power.Rotations.Front.fourth_mass
#check BGT.Gap.Power.Rotations.Front.Selected.pair_mass
#print axioms BGT.Gap.Power.Rotations.Front.Selected.pair_mass
#check BGT.Gap.Power.Rotations.Front.cut_bound
#print axioms BGT.Gap.Power.Rotations.Front.cut_bound
#check BGT.Gap.Power.Rotations.Front.peak_control
#print axioms BGT.Gap.Power.Rotations.Front.peak_control
#check BGT.Gap.Power.Rotations.Front.peak_budget
#print axioms BGT.Gap.Power.Rotations.Front.peak_budget
#check BGT.Gap.Power.Rotations.Front.Selected.enlarge
#print axioms BGT.Gap.Power.Rotations.Front.Selected.enlarge
#check BGT.Gap.Power.Rotations.Front.Selected.captured
#print axioms BGT.Gap.Power.Rotations.Front.Selected.captured
#check BGT.Gap.Power.Rotations.Front.Selected.one_slot
#print axioms BGT.Gap.Power.Rotations.Front.Selected.one_slot
#check BGT.Gap.Power.Rotations.Front.slot_cov
#print axioms BGT.Gap.Power.Rotations.Front.slot_cov
#check BGT.Gap.Power.Rotations.Front.Decomposes.partial_trace
#print axioms BGT.Gap.Power.Rotations.Front.Decomposes.partial_trace
#check BGT.Gap.Power.Rotations.Front.move_of_test
#print axioms BGT.Gap.Power.Rotations.Front.move_of_test
#check BGT.Gap.Power.Rotations.Front.Decomposes.slot_fixed
#print axioms BGT.Gap.Power.Rotations.Front.Decomposes.slot_fixed
#check BGT.Gap.Power.Rotations.Front.slot_dominate
#print axioms BGT.Gap.Power.Rotations.Front.slot_dominate
#check BGT.Gap.Power.Rotations.Front.Selected.slot
#print axioms BGT.Gap.Power.Rotations.Front.Selected.slot
#check BGT.Gap.Power.Rotations.Front.Selected.pair_slots
#print axioms BGT.Gap.Power.Rotations.Front.Selected.pair_slots
#check BGT.Gap.Power.Rotations.Front.weighted_at
#print axioms BGT.Gap.Power.Rotations.Front.weighted_at
#check BGT.Gap.Power.Rotations.Front.decomp_diag
#print axioms BGT.Gap.Power.Rotations.Front.decomp_diag
#check BGT.Gap.Power.Rotations.Front.packet_low
#print axioms BGT.Gap.Power.Rotations.Front.packet_low
#check BGT.Gap.Power.Rotations.Front.compress_packet
#print axioms BGT.Gap.Power.Rotations.Front.compress_packet
#check BGT.Gap.Power.Rotations.Front.cut_positive
#print axioms BGT.Gap.Power.Rotations.Front.cut_positive
#check BGT.Gap.Power.Rotations.Front.packet_cut
#print axioms BGT.Gap.Power.Rotations.Front.packet_cut
#check BGT.Gap.Power.Rotations.Front.clip_norm
#print axioms BGT.Gap.Power.Rotations.Front.clip_norm
#check BGT.Gap.Power.Rotations.Front.clip_adjoint
#print axioms BGT.Gap.Power.Rotations.Front.clip_adjoint
#check BGT.Gap.Power.Rotations.Front.Selected.compress_pair
#print axioms BGT.Gap.Power.Rotations.Front.Selected.compress_pair
#check BGT.Gap.Power.Rotations.Front.pair_budget
#print axioms BGT.Gap.Power.Rotations.Front.pair_budget
#check BGT.Gap.Power.Rotations.Front.pair_save
#print axioms BGT.Gap.Power.Rotations.Front.pair_save
#check BGT.Gap.Power.Rotations.Front.Selected.pair_purity
#print axioms BGT.Gap.Power.Rotations.Front.Selected.pair_purity
#check BGT.Gap.Power.Rotations.Front.FieldData.pair_projection
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.pair_projection
#check BGT.Gap.Power.Rotations.Front.trace_tilt
#print axioms BGT.Gap.Power.Rotations.Front.trace_tilt
#check BGT.Gap.Power.Rotations.Front.trace_tilt_mean
#print axioms BGT.Gap.Power.Rotations.Front.trace_tilt_mean
#check BGT.Gap.Power.Rotations.Front.tilt_cov
#print axioms BGT.Gap.Power.Rotations.Front.tilt_cov
#check BGT.Gap.Power.Rotations.Front.tilt_shrink
#print axioms BGT.Gap.Power.Rotations.Front.tilt_shrink
#check BGT.Gap.Power.Rotations.Front.mean_limit
#print axioms BGT.Gap.Power.Rotations.Front.mean_limit
#check BGT.Gap.Power.Rotations.Front.turn_pick
#print axioms BGT.Gap.Power.Rotations.Front.turn_pick
#check BGT.Gap.Power.Rotations.Front.orient_length
#print axioms BGT.Gap.Power.Rotations.Front.orient_length
#check BGT.Gap.Power.Rotations.Front.orient_law
#print axioms BGT.Gap.Power.Rotations.Front.orient_law
#check BGT.Gap.Power.Rotations.Front.orient_count
#print axioms BGT.Gap.Power.Rotations.Front.orient_count
#check BGT.Gap.Power.Rotations.Front.orient_box
#print axioms BGT.Gap.Power.Rotations.Front.orient_box
#check BGT.Gap.Power.Rotations.Front.clock_add
#print axioms BGT.Gap.Power.Rotations.Front.clock_add
#check BGT.Gap.Power.Rotations.Front.FieldData.later
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.later
#check BGT.Gap.Power.Rotations.Front.FieldData.positive
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.positive
#check BGT.Gap.Power.Rotations.Front.FieldData.orient
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.orient
#check BGT.Gap.Power.Rotations.Front.FieldData.clock_slot
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.clock_slot
#check BGT.Gap.Power.Rotations.Front.tilt_fit
#print axioms BGT.Gap.Power.Rotations.Front.tilt_fit
#check BGT.Gap.Power.Rotations.Front.normalize_fix
#print axioms BGT.Gap.Power.Rotations.Front.normalize_fix
#check BGT.Gap.Power.Rotations.Front.FieldData.turning
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.turning
#check BGT.Gap.Power.Rotations.Front.quiet_pair
#print axioms BGT.Gap.Power.Rotations.Front.quiet_pair
#check BGT.Gap.Power.Rotations.Front.end_record
#print axioms BGT.Gap.Power.Rotations.Front.end_record
#check BGT.Gap.Power.Rotations.Front.Turning.repeat
#print axioms BGT.Gap.Power.Rotations.Front.Turning.repeat
#check BGT.Gap.Power.Rotations.Front.turn_small
#print axioms BGT.Gap.Power.Rotations.Front.turn_small
#check BGT.Gap.Power.Rotations.Front.turn_fee_fit
#print axioms BGT.Gap.Power.Rotations.Front.turn_fee_fit
#check BGT.Gap.Power.Rotations.Front.turn_close
#print axioms BGT.Gap.Power.Rotations.Front.turn_close
#check BGT.Gap.Power.Rotations.Front.factor_close
#print axioms BGT.Gap.Power.Rotations.Front.factor_close
#check BGT.Gap.Power.Rotations.Front.Turning.no_records
#print axioms BGT.Gap.Power.Rotations.Front.Turning.no_records
#check BGT.Gap.Power.Rotations.Front.Turning.rotated
#print axioms BGT.Gap.Power.Rotations.Front.Turning.rotated
#check BGT.Gap.Power.Rotations.Front.probe_large
#print axioms BGT.Gap.Power.Rotations.Front.probe_large
#check BGT.Gap.Power.Rotations.Front.probe_power
#print axioms BGT.Gap.Power.Rotations.Front.probe_power
#check BGT.Gap.Power.Rotations.Front.probe_fee
#print axioms BGT.Gap.Power.Rotations.Front.probe_fee
#check BGT.Gap.Power.Rotations.Front.probe_margin
#print axioms BGT.Gap.Power.Rotations.Front.probe_margin
#check BGT.Gap.Power.Rotations.Front.probes_short
#print axioms BGT.Gap.Power.Rotations.Front.probes_short
#check BGT.Gap.Power.Rotations.Front.Turning.tracks
#print axioms BGT.Gap.Power.Rotations.Front.Turning.tracks
#check BGT.Gap.Power.Rotations.Front.Turning.probe_cell
#print axioms BGT.Gap.Power.Rotations.Front.Turning.probe_cell
#check BGT.Gap.Power.Rotations.Front.probe_output
#print axioms BGT.Gap.Power.Rotations.Front.probe_output
#check BGT.Gap.Power.Rotations.Front.Visible.image
#print axioms BGT.Gap.Power.Rotations.Front.Visible.image
#check BGT.Gap.Power.Rotations.Front.image_record
#print axioms BGT.Gap.Power.Rotations.Front.image_record
#check BGT.Gap.Power.Rotations.Front.probe_resolution
#print axioms BGT.Gap.Power.Rotations.Front.probe_resolution
#check BGT.Gap.Power.Rotations.Front.probe_factor
#print axioms BGT.Gap.Power.Rotations.Front.probe_factor
#check BGT.Gap.Power.Rotations.Front.Turning.no_sample
#print axioms BGT.Gap.Power.Rotations.Front.Turning.no_sample
#check BGT.Gap.Power.Rotations.Front.Spread.lower
#print axioms BGT.Gap.Power.Rotations.Front.Spread.lower
#check BGT.Gap.Power.Rotations.Front.FieldData.spectral_room
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.spectral_room
#check BGT.Gap.Power.Rotations.Front.FieldData.spread_lower
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.spread_lower
#check BGT.Gap.Power.Rotations.Front.sample_fit
#print axioms BGT.Gap.Power.Rotations.Front.sample_fit
#check BGT.Gap.Power.Rotations.Front.probe_headroom
#print axioms BGT.Gap.Power.Rotations.Front.probe_headroom
#check BGT.Gap.Power.Rotations.Front.lower_displacement
#print axioms BGT.Gap.Power.Rotations.Front.lower_displacement
#check BGT.Gap.Power.Rotations.Front.sample_lower
#print axioms BGT.Gap.Power.Rotations.Front.sample_lower
#check BGT.Gap.Power.Rotations.Front.FieldData.visible
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.visible
#check BGT.Gap.Power.Rotations.Front.sample_error
#print axioms BGT.Gap.Power.Rotations.Front.sample_error
#check BGT.Gap.Power.Rotations.Front.sign_list
#print axioms BGT.Gap.Power.Rotations.Front.sign_list
#check BGT.Gap.Power.Rotations.Front.raw_total
#print axioms BGT.Gap.Power.Rotations.Front.raw_total
#check BGT.Gap.Power.Rotations.Front.raw_cov
#print axioms BGT.Gap.Power.Rotations.Front.raw_cov
#check BGT.Gap.Power.Rotations.Front.variance_budget
#print axioms BGT.Gap.Power.Rotations.Front.variance_budget
#check BGT.Gap.Power.Rotations.Front.FieldData.sign_criterion
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.sign_criterion
#check BGT.Gap.Power.Rotations.Front.trace_little
#print axioms BGT.Gap.Power.Rotations.Front.trace_little
#check BGT.Gap.Power.Rotations.Front.flat_spread
#print axioms BGT.Gap.Power.Rotations.Front.flat_spread
#check BGT.Gap.Power.Rotations.Front.trace_shift
#print axioms BGT.Gap.Power.Rotations.Front.trace_shift
#check BGT.Gap.Power.Rotations.Front.nearby_spread
#print axioms BGT.Gap.Power.Rotations.Front.nearby_spread
#check BGT.Gap.Power.Rotations.Front.flat_room
#print axioms BGT.Gap.Power.Rotations.Front.flat_room
#check BGT.Gap.Power.Rotations.Front.shift_flat
#print axioms BGT.Gap.Power.Rotations.Front.shift_flat
#check BGT.Gap.Power.Rotations.Front.level_nonneg
#print axioms BGT.Gap.Power.Rotations.Front.level_nonneg
#check BGT.Gap.Power.Rotations.Front.level_series
#print axioms BGT.Gap.Power.Rotations.Front.level_series
#check BGT.Gap.Power.Rotations.Front.screen_norm
#print axioms BGT.Gap.Power.Rotations.Front.screen_norm
#check BGT.Gap.Power.Rotations.Front.sign_sum
#print axioms BGT.Gap.Power.Rotations.Front.sign_sum
#check BGT.Gap.Power.Rotations.Front.few_probes
#print axioms BGT.Gap.Power.Rotations.Front.few_probes
#check BGT.Gap.Power.Rotations.Front.few_budget
#print axioms BGT.Gap.Power.Rotations.Front.few_budget
#check BGT.Gap.Power.Rotations.Front.FieldData.low_orders
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.low_orders
#check BGT.Gap.Power.Rotations.Front.raw_transport
#print axioms BGT.Gap.Power.Rotations.Front.raw_transport
#check BGT.Gap.Power.Rotations.Front.raw_clip
#print axioms BGT.Gap.Power.Rotations.Front.raw_clip
#check BGT.Gap.Power.Rotations.Front.raw_harmonic
#print axioms BGT.Gap.Power.Rotations.Front.raw_harmonic
#check BGT.Gap.Power.Rotations.Front.raw_rows
#print axioms BGT.Gap.Power.Rotations.Front.raw_rows
#check BGT.Gap.Power.Rotations.Front.reframe_rows_off
#print axioms BGT.Gap.Power.Rotations.Front.reframe_rows_off
#check BGT.Gap.Power.Rotations.Front.one_mask
#print axioms BGT.Gap.Power.Rotations.Front.one_mask
#check BGT.Gap.Power.Rotations.Front.one_purity
#print axioms BGT.Gap.Power.Rotations.Front.one_purity
#check BGT.Gap.Power.Rotations.Front.Selected.one_variance
#print axioms BGT.Gap.Power.Rotations.Front.Selected.one_variance
#check BGT.Gap.Power.Rotations.Front.Selected.force_triple
#print axioms BGT.Gap.Power.Rotations.Front.Selected.force_triple
#check BGT.Gap.Power.Rotations.Front.WindowAt.reduce
#print axioms BGT.Gap.Power.Rotations.Front.WindowAt.reduce
#check BGT.Gap.Power.Rotations.Front.Selected.tight
#print axioms BGT.Gap.Power.Rotations.Front.Selected.tight
#check BGT.Gap.Power.Rotations.Front.wide_budget
#print axioms BGT.Gap.Power.Rotations.Front.wide_budget
#check BGT.Gap.Power.Rotations.Front.Selected.wide_small
#print axioms BGT.Gap.Power.Rotations.Front.Selected.wide_small
#check BGT.Gap.Power.Rotations.Front.band_quad
#print axioms BGT.Gap.Power.Rotations.Front.band_quad
#check BGT.Gap.Power.Rotations.Front.trace_band
#print axioms BGT.Gap.Power.Rotations.Front.trace_band
#check BGT.Gap.Power.Rotations.Front.band_rank
#print axioms BGT.Gap.Power.Rotations.Front.band_rank
#check BGT.Gap.Power.Rotations.Front.band_spread
#print axioms BGT.Gap.Power.Rotations.Front.band_spread
#check BGT.Gap.Power.Rotations.Front.pass_budget
#print axioms BGT.Gap.Power.Rotations.Front.pass_budget
#check BGT.Gap.Power.Rotations.Front.pass_room
#print axioms BGT.Gap.Power.Rotations.Front.pass_room
#check BGT.Gap.Power.Rotations.Front.Selected.wide_spread
#print axioms BGT.Gap.Power.Rotations.Front.Selected.wide_spread
#check BGT.Gap.Power.Rotations.Front.Steady.relax
#print axioms BGT.Gap.Power.Rotations.Front.Steady.relax
#check BGT.Gap.Power.Rotations.Front.Steady.tracks
#print axioms BGT.Gap.Power.Rotations.Front.Steady.tracks
#check BGT.Gap.Power.Rotations.Front.Steady.first
#print axioms BGT.Gap.Power.Rotations.Front.Steady.first
#check BGT.Gap.Power.Rotations.Front.Steady.pairs
#print axioms BGT.Gap.Power.Rotations.Front.Steady.pairs
#check BGT.Gap.Power.Rotations.Front.Steady.twin
#print axioms BGT.Gap.Power.Rotations.Front.Steady.twin
#check BGT.Gap.Power.Rotations.Front.Selected.time_cost
#print axioms BGT.Gap.Power.Rotations.Front.Selected.time_cost
#check BGT.Gap.Power.Rotations.Front.Selected.steady_triple
#print axioms BGT.Gap.Power.Rotations.Front.Selected.steady_triple
#check BGT.Gap.Power.Rotations.Front.full_screen
#print axioms BGT.Gap.Power.Rotations.Front.full_screen
#check BGT.Gap.Power.Rotations.Front.Selected.forbid_cuts
#print axioms BGT.Gap.Power.Rotations.Front.Selected.forbid_cuts
#check BGT.Gap.Power.Rotations.Front.raw_gram
#print axioms BGT.Gap.Power.Rotations.Front.raw_gram
#check BGT.Gap.Power.Rotations.Front.raw_unit
#print axioms BGT.Gap.Power.Rotations.Front.raw_unit
#check BGT.Gap.Power.Rotations.Front.weighted_energy
#print axioms BGT.Gap.Power.Rotations.Front.weighted_energy
#check BGT.Gap.Power.Rotations.Front.trace_loss
#print axioms BGT.Gap.Power.Rotations.Front.trace_loss
#check BGT.Gap.Power.Rotations.Front.tuple_energy
#print axioms BGT.Gap.Power.Rotations.Front.tuple_energy
#check BGT.Gap.Power.Rotations.Front.Mixing.lower
#print axioms BGT.Gap.Power.Rotations.Front.Mixing.lower
#check BGT.Gap.Power.Rotations.Front.weight_vector
#print axioms BGT.Gap.Power.Rotations.Front.weight_vector
#check BGT.Gap.Power.Rotations.Front.mixture_mono
#print axioms BGT.Gap.Power.Rotations.Front.mixture_mono
#check BGT.Gap.Power.Rotations.Front.Mixing.linear
#print axioms BGT.Gap.Power.Rotations.Front.Mixing.linear
#check BGT.Gap.Power.Rotations.Front.sq_inner_bound
#print axioms BGT.Gap.Power.Rotations.Front.sq_inner_bound
#check BGT.Gap.Power.Rotations.Front.FrameBound.of_sum
#print axioms BGT.Gap.Power.Rotations.Front.FrameBound.of_sum
#check BGT.Gap.Power.Rotations.Front.FrameBound.op
#print axioms BGT.Gap.Power.Rotations.Front.FrameBound.op
#check BGT.Gap.Power.Rotations.Front.Mixing.slices
#print axioms BGT.Gap.Power.Rotations.Front.Mixing.slices
#check BGT.Gap.Power.Rotations.Front.Mixing.frame
#print axioms BGT.Gap.Power.Rotations.Front.Mixing.frame
#check BGT.Gap.Power.Rotations.Front.Mixing.slots
#print axioms BGT.Gap.Power.Rotations.Front.Mixing.slots
#check BGT.Gap.Power.Rotations.Front.sum_inner_square
#print axioms BGT.Gap.Power.Rotations.Front.sum_inner_square
#check BGT.Gap.Power.Rotations.Front.operator_sum
#print axioms BGT.Gap.Power.Rotations.Front.operator_sum
#check BGT.Gap.Power.Rotations.Front.TripleFlat.row
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.row
#check BGT.Gap.Power.Rotations.Front.TripleFlat.column
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.column
#check BGT.Gap.Power.Rotations.Front.double_pairing
#print axioms BGT.Gap.Power.Rotations.Front.double_pairing
#check BGT.Gap.Power.Rotations.Front.double_vector
#print axioms BGT.Gap.Power.Rotations.Front.double_vector
#check BGT.Gap.Power.Rotations.Front.double_left
#print axioms BGT.Gap.Power.Rotations.Front.double_left
#check BGT.Gap.Power.Rotations.Front.double_mass
#print axioms BGT.Gap.Power.Rotations.Front.double_mass
#check BGT.Gap.Power.Rotations.Front.TripleFlat.direct
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.direct
#check BGT.Gap.Power.Rotations.Front.hit_eval
#print axioms BGT.Gap.Power.Rotations.Front.hit_eval
#check BGT.Gap.Power.Rotations.Front.double_middle
#print axioms BGT.Gap.Power.Rotations.Front.double_middle
#check BGT.Gap.Power.Rotations.Front.double_last
#print axioms BGT.Gap.Power.Rotations.Front.double_last
#check BGT.Gap.Power.Rotations.Front.TripleFlat.hit_total
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.hit_total
#check BGT.Gap.Power.Rotations.Front.TripleFlat.middle
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.middle
#check BGT.Gap.Power.Rotations.Front.TripleFlat.last
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.last
#check BGT.Gap.Power.Rotations.Front.TripleFlat.first_sq
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.first_sq
#check BGT.Gap.Power.Rotations.Front.TripleFlat.next_sq
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.next_sq
#check BGT.Gap.Power.Rotations.Front.double_flip
#print axioms BGT.Gap.Power.Rotations.Front.double_flip
#check BGT.Gap.Power.Rotations.Front.TripleFlat.output
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.output
#check BGT.Gap.Power.Rotations.Front.lin_entry
#print axioms BGT.Gap.Power.Rotations.Front.lin_entry
#check BGT.Gap.Power.Rotations.Front.lin_norm
#print axioms BGT.Gap.Power.Rotations.Front.lin_norm
#check BGT.Gap.Power.Rotations.Front.double_first_vector
#print axioms BGT.Gap.Power.Rotations.Front.double_first_vector
#check BGT.Gap.Power.Rotations.Front.double_second_vector
#print axioms BGT.Gap.Power.Rotations.Front.double_second_vector
#check BGT.Gap.Power.Rotations.Front.double_third_vector
#print axioms BGT.Gap.Power.Rotations.Front.double_third_vector
#check BGT.Gap.Power.Rotations.Front.TripleFlat.first_vector
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.first_vector
#check BGT.Gap.Power.Rotations.Front.TripleFlat.middle_vector
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.middle_vector
#check BGT.Gap.Power.Rotations.Front.TripleFlat.last_vector
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.last_vector
#check BGT.Gap.Power.Rotations.Front.tile_bound
#print axioms BGT.Gap.Power.Rotations.Front.tile_bound
#check BGT.Gap.Power.Rotations.Front.vector_cut
#print axioms BGT.Gap.Power.Rotations.Front.vector_cut
#check BGT.Gap.Power.Rotations.Front.reverse_frame
#print axioms BGT.Gap.Power.Rotations.Front.reverse_frame
#check BGT.Gap.Power.Rotations.Front.scalar_cut
#print axioms BGT.Gap.Power.Rotations.Front.scalar_cut
#check BGT.Gap.Power.Rotations.Front.ThreeIndex.swap
#print axioms BGT.Gap.Power.Rotations.Front.ThreeIndex.swap
#check BGT.Gap.Power.Rotations.Front.ThreeIndex.last
#print axioms BGT.Gap.Power.Rotations.Front.ThreeIndex.last
#check BGT.Gap.Power.Rotations.Front.ThreeIndex.coop
#print axioms BGT.Gap.Power.Rotations.Front.ThreeIndex.coop
#check BGT.Gap.Power.Rotations.Front.ThreeIndex.bounds
#print axioms BGT.Gap.Power.Rotations.Front.ThreeIndex.bounds
#check BGT.Gap.Power.Rotations.Front.ThreeIndex.index
#print axioms BGT.Gap.Power.Rotations.Front.ThreeIndex.index
#check BGT.Gap.Power.Rotations.Front.TripleFlat.cuts
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.cuts
#check BGT.Gap.Power.Rotations.Front.ThreeIndex.sum
#print axioms BGT.Gap.Power.Rotations.Front.ThreeIndex.sum
#check BGT.Gap.Power.Rotations.Front.ThreeIndex.energy
#print axioms BGT.Gap.Power.Rotations.Front.ThreeIndex.energy
#check BGT.Gap.Power.Rotations.Front.TripleFlat.first_bound
#print axioms BGT.Gap.Power.Rotations.Front.TripleFlat.first_bound
#check BGT.Gap.Power.Rotations.Front.scale_energy
#print axioms BGT.Gap.Power.Rotations.Front.scale_energy
#check BGT.Gap.Power.Rotations.Front.FrameBound.scale
#print axioms BGT.Gap.Power.Rotations.Front.FrameBound.scale
#check BGT.Gap.Power.Rotations.Front.scale_purity
#print axioms BGT.Gap.Power.Rotations.Front.scale_purity
#check BGT.Gap.Power.Rotations.Front.Steady.scale
#print axioms BGT.Gap.Power.Rotations.Front.Steady.scale
#check BGT.Gap.Power.Rotations.Front.normalization
#print axioms BGT.Gap.Power.Rotations.Front.normalization
#check BGT.Gap.Power.Rotations.Front.normalization_cut
#print axioms BGT.Gap.Power.Rotations.Front.normalization_cut
#check BGT.Gap.Power.Rotations.Front.normalization_margin
#print axioms BGT.Gap.Power.Rotations.Front.normalization_margin
#check BGT.Gap.Power.Rotations.Front.normalized_tensor
#print axioms BGT.Gap.Power.Rotations.Front.normalized_tensor
#check BGT.Gap.Power.Rotations.Front.normal_motion
#print axioms BGT.Gap.Power.Rotations.Front.normal_motion
#check BGT.Gap.Power.Rotations.Front.enough_mass
#print axioms BGT.Gap.Power.Rotations.Front.enough_mass
#check BGT.Gap.Power.Rotations.Front.ThreeIndex.card
#print axioms BGT.Gap.Power.Rotations.Front.ThreeIndex.card
#check BGT.Gap.Power.Rotations.Front.Selected.no_fourth
#print axioms BGT.Gap.Power.Rotations.Front.Selected.no_fourth
#check BGT.Gap.Power.Rotations.Front.lone_eq
#print axioms BGT.Gap.Power.Rotations.Front.lone_eq
#check BGT.Gap.Power.Rotations.Front.lone_chart
#print axioms BGT.Gap.Power.Rotations.Front.lone_chart
#check BGT.Gap.Power.Rotations.Front.Listed.coord
#print axioms BGT.Gap.Power.Rotations.Front.Listed.coord
#check BGT.Gap.Power.Rotations.Front.Listed.energy
#print axioms BGT.Gap.Power.Rotations.Front.Listed.energy
#check BGT.Gap.Power.Rotations.Front.lone_three
#print axioms BGT.Gap.Power.Rotations.Front.lone_three
#check BGT.Gap.Power.Rotations.Front.Listed.twin
#print axioms BGT.Gap.Power.Rotations.Front.Listed.twin
#check BGT.Gap.Power.Rotations.Front.twin_support
#print axioms BGT.Gap.Power.Rotations.Front.twin_support
#check BGT.Gap.Power.Rotations.Front.Selected.no_listed
#print axioms BGT.Gap.Power.Rotations.Front.Selected.no_listed
#check BGT.Gap.Power.Rotations.Front.choose_pair
#print axioms BGT.Gap.Power.Rotations.Front.choose_pair
#check BGT.Gap.Power.Rotations.Front.TwoIndex.swap
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.swap
#check BGT.Gap.Power.Rotations.Front.TwoIndex.read
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.read
#check BGT.Gap.Power.Rotations.Front.TwoIndex.listed
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.listed
#check BGT.Gap.Power.Rotations.Front.TwoIndex.source_energy
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.source_energy
#check BGT.Gap.Power.Rotations.Front.columns_energy
#print axioms BGT.Gap.Power.Rotations.Front.columns_energy
#check BGT.Gap.Power.Rotations.Front.TwoIndex.mixing
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.mixing
#check BGT.Gap.Power.Rotations.Front.Selected.no_triple_flat
#print axioms BGT.Gap.Power.Rotations.Front.Selected.no_triple_flat
#check BGT.Gap.Power.Rotations.Front.TwoIndex.diff
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.diff
#check BGT.Gap.Power.Rotations.Front.vacant_ne
#print axioms BGT.Gap.Power.Rotations.Front.vacant_ne
#check BGT.Gap.Power.Rotations.Front.TwoIndex.combine
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.combine
#check BGT.Gap.Power.Rotations.Front.TwoIndex.single
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.single
#check BGT.Gap.Power.Rotations.Front.TwoIndex.flip
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.flip
#check BGT.Gap.Power.Rotations.Front.TwoIndex.across
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.across
#check BGT.Gap.Power.Rotations.Front.slot_acts
#print axioms BGT.Gap.Power.Rotations.Front.slot_acts
#check BGT.Gap.Power.Rotations.Front.Selected.moving_slots
#print axioms BGT.Gap.Power.Rotations.Front.Selected.moving_slots
#check BGT.Gap.Power.Rotations.Front.TwoIndex.pair
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.pair
#check BGT.Gap.Power.Rotations.Front.TwoIndex.gate
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.gate
#check BGT.Gap.Power.Rotations.Front.TwoIndex.masked
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.masked
#check BGT.Gap.Power.Rotations.Front.TwoIndex.project
#print axioms BGT.Gap.Power.Rotations.Front.TwoIndex.project
#check BGT.Gap.Power.Rotations.Front.masked_energy
#print axioms BGT.Gap.Power.Rotations.Front.masked_energy
#check BGT.Gap.Power.Rotations.Front.Selected.projected_slices
#print axioms BGT.Gap.Power.Rotations.Front.Selected.projected_slices
#check BGT.Gap.Power.Rotations.Front.Selected.screened_bound
#print axioms BGT.Gap.Power.Rotations.Front.Selected.screened_bound
#check BGT.Gap.Power.Rotations.Front.front_error
#print axioms BGT.Gap.Power.Rotations.Front.front_error
#check BGT.Gap.Power.Rotations.Front.swap_action
#print axioms BGT.Gap.Power.Rotations.Front.swap_action
#check BGT.Gap.Power.Rotations.Front.clip_sides
#print axioms BGT.Gap.Power.Rotations.Front.clip_sides
#check BGT.Gap.Power.Rotations.Front.clip_error
#print axioms BGT.Gap.Power.Rotations.Front.clip_error
#check BGT.Gap.Power.Rotations.Front.clip_comm
#print axioms BGT.Gap.Power.Rotations.Front.clip_comm
#check BGT.Gap.Power.Rotations.Front.first_packed
#print axioms BGT.Gap.Power.Rotations.Front.first_packed
#check BGT.Gap.Power.Rotations.Front.motion_regroup
#print axioms BGT.Gap.Power.Rotations.Front.motion_regroup
#check BGT.Gap.Power.Rotations.Front.motion_mask
#print axioms BGT.Gap.Power.Rotations.Front.motion_mask
#check BGT.Gap.Power.Rotations.Front.Steady.mask
#print axioms BGT.Gap.Power.Rotations.Front.Steady.mask
#check BGT.Gap.Power.Rotations.Front.two_masks
#print axioms BGT.Gap.Power.Rotations.Front.two_masks
#check BGT.Gap.Power.Rotations.Front.Steady.twice
#print axioms BGT.Gap.Power.Rotations.Front.Steady.twice
#check BGT.Gap.Power.Rotations.Front.Selected.no_harmonic
#print axioms BGT.Gap.Power.Rotations.Front.Selected.no_harmonic
#check BGT.Gap.Power.Rotations.Front.Angled.divide
#print axioms BGT.Gap.Power.Rotations.Front.Angled.divide
#check BGT.Gap.Power.Rotations.Front.proj_inner_bound
#print axioms BGT.Gap.Power.Rotations.Front.proj_inner_bound
#check BGT.Gap.Power.Rotations.Front.Angled.total
#print axioms BGT.Gap.Power.Rotations.Front.Angled.total
#check BGT.Gap.Power.Rotations.Front.Angled.outer
#print axioms BGT.Gap.Power.Rotations.Front.Angled.outer
#check BGT.Gap.Power.Rotations.Front.Angled.inner
#print axioms BGT.Gap.Power.Rotations.Front.Angled.inner
#check BGT.Gap.Power.Rotations.Front.Angled.motion
#print axioms BGT.Gap.Power.Rotations.Front.Angled.motion
#check BGT.Gap.Power.Rotations.Front.first_space_apply
#print axioms BGT.Gap.Power.Rotations.Front.first_space_apply
#check BGT.Gap.Power.Rotations.Front.first_space_orth
#print axioms BGT.Gap.Power.Rotations.Front.first_space_orth
#check BGT.Gap.Power.Rotations.Front.first_space_equiv
#print axioms BGT.Gap.Power.Rotations.Front.first_space_equiv
#check BGT.Gap.Power.Rotations.Front.joint_left
#print axioms BGT.Gap.Power.Rotations.Front.joint_left
#check BGT.Gap.Power.Rotations.Front.joint_right
#print axioms BGT.Gap.Power.Rotations.Front.joint_right
#check BGT.Gap.Power.Rotations.Front.joint_norm
#print axioms BGT.Gap.Power.Rotations.Front.joint_norm
#check BGT.Gap.Power.Rotations.Front.joint_close
#print axioms BGT.Gap.Power.Rotations.Front.joint_close
#check BGT.Gap.Power.Rotations.Front.joint_move
#print axioms BGT.Gap.Power.Rotations.Front.joint_move
#check BGT.Gap.Power.Rotations.Front.FieldData.rank_ratio
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.rank_ratio
#check BGT.Gap.Power.Rotations.Front.FieldData.insertion_cost
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.insertion_cost
#check BGT.Gap.Power.Rotations.Front.FieldData.insertion_cap
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.insertion_cap
#check BGT.Gap.Power.Rotations.Front.FieldData.insertion_angle
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.insertion_angle
#check BGT.Gap.Power.Rotations.Front.FieldData.projection_cap
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.projection_cap
#check BGT.Gap.Power.Rotations.Front.read_energy
#print axioms BGT.Gap.Power.Rotations.Front.read_energy
#check BGT.Gap.Power.Rotations.Front.read_cov
#print axioms BGT.Gap.Power.Rotations.Front.read_cov
#check BGT.Gap.Power.Rotations.Front.read_steady
#print axioms BGT.Gap.Power.Rotations.Front.read_steady
#check BGT.Gap.Power.Rotations.Front.spread_after
#print axioms BGT.Gap.Power.Rotations.Front.spread_after
#check BGT.Gap.Power.Rotations.Front.Selected.stable_inserts
#print axioms BGT.Gap.Power.Rotations.Front.Selected.stable_inserts
#check BGT.Gap.Power.Rotations.Front.Selected.joint_tensor
#print axioms BGT.Gap.Power.Rotations.Front.Selected.joint_tensor
#check BGT.Gap.Power.Rotations.Front.Selected.joint_price
#print axioms BGT.Gap.Power.Rotations.Front.Selected.joint_price
#check BGT.Gap.Power.Rotations.Front.Selected.low_residual
#print axioms BGT.Gap.Power.Rotations.Front.Selected.low_residual
#check BGT.Gap.Power.Rotations.Front.slot_defect
#print axioms BGT.Gap.Power.Rotations.Front.slot_defect
#check BGT.Gap.Power.Rotations.Front.poly_under
#print axioms BGT.Gap.Power.Rotations.Front.poly_under
#check BGT.Gap.Power.Rotations.Front.cut_factor
#print axioms BGT.Gap.Power.Rotations.Front.cut_factor
#check BGT.Gap.Power.Rotations.Front.cut_flat
#print axioms BGT.Gap.Power.Rotations.Front.cut_flat
#check BGT.Gap.Power.Rotations.Front.FieldData.one_removal
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.one_removal
#check BGT.Gap.Power.Rotations.Front.Removal.repeat
#print axioms BGT.Gap.Power.Rotations.Front.Removal.repeat
#check BGT.Gap.Power.Rotations.Front.Selected.capture_price
#print axioms BGT.Gap.Power.Rotations.Front.Selected.capture_price
#check BGT.Gap.Power.Rotations.Front.Selected.low_removal
#print axioms BGT.Gap.Power.Rotations.Front.Selected.low_removal
#check BGT.Gap.Power.Rotations.Front.repeat_price
#print axioms BGT.Gap.Power.Rotations.Front.repeat_price
#check BGT.Gap.Power.Rotations.Front.repeat_decay
#print axioms BGT.Gap.Power.Rotations.Front.repeat_decay
#check BGT.Gap.Power.Rotations.Front.repeat_fit
#print axioms BGT.Gap.Power.Rotations.Front.repeat_fit
#check BGT.Gap.Power.Rotations.Front.repeat_small
#print axioms BGT.Gap.Power.Rotations.Front.repeat_small
#check BGT.Gap.Power.Rotations.Front.Selected.low_fit
#print axioms BGT.Gap.Power.Rotations.Front.Selected.low_fit
#check BGT.Gap.Power.Rotations.Front.Selected.masked_bound
#print axioms BGT.Gap.Power.Rotations.Front.Selected.masked_bound
#check BGT.Gap.Power.Rotations.Front.Selected.small_tests
#print axioms BGT.Gap.Power.Rotations.Front.Selected.small_tests
#check BGT.Gap.Power.Rotations.Front.Selected.many_tests
#print axioms BGT.Gap.Power.Rotations.Front.Selected.many_tests
#check BGT.Gap.Power.Rotations.Front.eigen_nest
#print axioms BGT.Gap.Power.Rotations.Front.eigen_nest
#check BGT.Gap.Power.Rotations.Front.aligned_index
#print axioms BGT.Gap.Power.Rotations.Front.aligned_index
#check BGT.Gap.Power.Rotations.Front.align_two
#print axioms BGT.Gap.Power.Rotations.Front.align_two
#check BGT.Gap.Power.Rotations.Front.aligned_extra_count
#print axioms BGT.Gap.Power.Rotations.Front.aligned_extra_count
#check BGT.Gap.Power.Rotations.Front.smaller_trace
#print axioms BGT.Gap.Power.Rotations.Front.smaller_trace
#check BGT.Gap.Power.Rotations.Front.supported_fee
#print axioms BGT.Gap.Power.Rotations.Front.supported_fee
#check BGT.Gap.Power.Rotations.Front.close_with_fee
#print axioms BGT.Gap.Power.Rotations.Front.close_with_fee
#check BGT.Gap.Power.Rotations.Front.dim_ceiling
#print axioms BGT.Gap.Power.Rotations.Front.dim_ceiling
#check BGT.Gap.Power.Rotations.Front.growing_tail
#print axioms BGT.Gap.Power.Rotations.Front.growing_tail
#check BGT.Gap.Power.Rotations.Front.growing_dust
#print axioms BGT.Gap.Power.Rotations.Front.growing_dust
#check BGT.Gap.Power.Rotations.Front.growing_price
#print axioms BGT.Gap.Power.Rotations.Front.growing_price
#check BGT.Gap.Power.Rotations.Front.growing_probes
#print axioms BGT.Gap.Power.Rotations.Front.growing_probes
#check BGT.Gap.Power.Rotations.Front.growing_rate
#print axioms BGT.Gap.Power.Rotations.Front.growing_rate
#check BGT.Gap.Power.Rotations.Front.FieldData.growing_sum
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.growing_sum
#check BGT.Gap.Power.Rotations.Front.Selected.high_residual
#print axioms BGT.Gap.Power.Rotations.Front.Selected.high_residual
#check BGT.Gap.Power.Rotations.Front.Selected.full_removal
#print axioms BGT.Gap.Power.Rotations.Front.Selected.full_removal
#check BGT.Gap.Power.Rotations.Front.FieldData.full_removal
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.full_removal
#check BGT.Gap.Power.Rotations.Front.order_min
#print axioms BGT.Gap.Power.Rotations.Front.order_min
#check BGT.Gap.Power.Rotations.Front.order_positive
#print axioms BGT.Gap.Power.Rotations.Front.order_positive
#check BGT.Gap.Power.Rotations.Front.order_recur
#print axioms BGT.Gap.Power.Rotations.Front.order_recur
#check BGT.Gap.Power.Rotations.Front.order_pay
#print axioms BGT.Gap.Power.Rotations.Front.order_pay
#check BGT.Gap.Power.Rotations.Front.order_start
#print axioms BGT.Gap.Power.Rotations.Front.order_start
#check BGT.Gap.Power.Rotations.Front.order_spend
#print axioms BGT.Gap.Power.Rotations.Front.order_spend
#check BGT.Gap.Power.Rotations.Front.OrderMove.six
#print axioms BGT.Gap.Power.Rotations.Front.OrderMove.six
#check BGT.Gap.Power.Rotations.Front.order_zero
#print axioms BGT.Gap.Power.Rotations.Front.order_zero
#check BGT.Gap.Power.Rotations.Front.order_parts
#print axioms BGT.Gap.Power.Rotations.Front.order_parts
#check BGT.Gap.Power.Rotations.Front.order_branch
#print axioms BGT.Gap.Power.Rotations.Front.order_branch
#check BGT.Gap.Power.Rotations.Front.order_step
#print axioms BGT.Gap.Power.Rotations.Front.order_step
#check BGT.Gap.Power.Rotations.Front.order_move
#print axioms BGT.Gap.Power.Rotations.Front.order_move
#check BGT.Gap.Power.Rotations.Front.order_cycles
#print axioms BGT.Gap.Power.Rotations.Front.order_cycles
#check BGT.Gap.Power.Rotations.Front.order_exact
#print axioms BGT.Gap.Power.Rotations.Front.order_exact
#check BGT.Gap.Power.Rotations.Front.order_invariant
#print axioms BGT.Gap.Power.Rotations.Front.order_invariant
#check BGT.Gap.Power.Rotations.Front.law_span
#print axioms BGT.Gap.Power.Rotations.Front.law_span
#check BGT.Gap.Power.Rotations.Front.FieldData.short_comparison
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.short_comparison
#check BGT.Gap.Power.Rotations.Front.law_columns
#print axioms BGT.Gap.Power.Rotations.Front.law_columns
#check BGT.Gap.Power.Rotations.Front.FieldData.column_error
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.column_error
#check BGT.Gap.Power.Rotations.Front.FieldData.test_moments
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.test_moments
#check BGT.Gap.Power.Rotations.Front.law_accuracy
#print axioms BGT.Gap.Power.Rotations.Front.law_accuracy
#check BGT.Gap.Power.Rotations.Front.FieldData.design
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.design
#check BGT.Gap.Power.Rotations.Front.root_window
#print axioms BGT.Gap.Power.Rotations.Front.root_window
#check BGT.Gap.Power.Rotations.Front.RootWindow.upper
#print axioms BGT.Gap.Power.Rotations.Front.RootWindow.upper
#check BGT.Gap.Power.Rotations.Front.RootWindow.lower
#print axioms BGT.Gap.Power.Rotations.Front.RootWindow.lower
#check BGT.Gap.Power.Rotations.Front.RootWindow.order
#print axioms BGT.Gap.Power.Rotations.Front.RootWindow.order
#check BGT.Gap.Power.Rotations.Front.RootWindow.precision
#print axioms BGT.Gap.Power.Rotations.Front.RootWindow.precision
#check BGT.Gap.Power.Rotations.Front.FieldDesign.moments
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.moments
#check BGT.Gap.Power.Rotations.Front.pulse_ranks
#print axioms BGT.Gap.Power.Rotations.Front.pulse_ranks
#check BGT.Gap.Power.Rotations.Front.root_coeff
#print axioms BGT.Gap.Power.Rotations.Front.root_coeff
#check BGT.Gap.Power.Rotations.Front.noise_floor
#print axioms BGT.Gap.Power.Rotations.Front.noise_floor
#check BGT.Gap.Power.Rotations.Front.pulse_noise
#print axioms BGT.Gap.Power.Rotations.Front.pulse_noise
#check BGT.Gap.Power.Rotations.Front.pulse_size
#print axioms BGT.Gap.Power.Rotations.Front.pulse_size
#check BGT.Gap.Power.Rotations.Front.FieldDesign.pulse_data
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.pulse_data
#check BGT.Gap.Power.Rotations.Front.FieldDesign.pulse_cut
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.pulse_cut
#check BGT.Gap.Power.Rotations.Front.pulse_span
#print axioms BGT.Gap.Power.Rotations.Front.pulse_span
#check BGT.Gap.Power.Rotations.Front.FieldDesign.atom
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.atom
#check BGT.Gap.Power.Rotations.Front.FieldData.pulse_pack
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.pulse_pack
#check BGT.Gap.Power.Rotations.Front.FieldDesign.off_line
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.off_line
#check BGT.Gap.Power.Rotations.Front.FieldDesign.off_difference
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.off_difference
#check BGT.Gap.Power.Rotations.Front.LineScalar.line
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.line
#check BGT.Gap.Power.Rotations.Front.LineScalar.comm
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.comm
#check BGT.Gap.Power.Rotations.Front.line_scalar
#print axioms BGT.Gap.Power.Rotations.Front.line_scalar
#check BGT.Gap.Power.Rotations.Front.scaled_line
#print axioms BGT.Gap.Power.Rotations.Front.scaled_line
#check BGT.Gap.Power.Rotations.Front.off_bound
#print axioms BGT.Gap.Power.Rotations.Front.off_bound
#check BGT.Gap.Power.Rotations.Front.polar_test
#print axioms BGT.Gap.Power.Rotations.Front.polar_test
#check BGT.Gap.Power.Rotations.Front.line_compare
#print axioms BGT.Gap.Power.Rotations.Front.line_compare
#check BGT.Gap.Power.Rotations.Front.gate_total
#print axioms BGT.Gap.Power.Rotations.Front.gate_total
#check BGT.Gap.Power.Rotations.Front.in_field_space
#print axioms BGT.Gap.Power.Rotations.Front.in_field_space
#check BGT.Gap.Power.Rotations.Front.line_trace
#print axioms BGT.Gap.Power.Rotations.Front.line_trace
#check BGT.Gap.Power.Rotations.Front.total_test
#print axioms BGT.Gap.Power.Rotations.Front.total_test
#check BGT.Gap.Power.Rotations.Front.twist_cancel
#print axioms BGT.Gap.Power.Rotations.Front.twist_cancel
#check BGT.Gap.Power.Rotations.Front.conjugate_entry
#print axioms BGT.Gap.Power.Rotations.Front.conjugate_entry
#check BGT.Gap.Power.Rotations.Front.quiet_corner
#print axioms BGT.Gap.Power.Rotations.Front.quiet_corner
#check BGT.Gap.Power.Rotations.Front.quiet_budget
#print axioms BGT.Gap.Power.Rotations.Front.quiet_budget
#check BGT.Gap.Power.Rotations.Front.quiet_absorb
#print axioms BGT.Gap.Power.Rotations.Front.quiet_absorb
#check BGT.Gap.Power.Rotations.Front.FieldDesign.quiet_step
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.quiet_step
#check BGT.Gap.Power.Rotations.Front.turn_norm
#print axioms BGT.Gap.Power.Rotations.Front.turn_norm
#check BGT.Gap.Power.Rotations.Front.error_reversed
#print axioms BGT.Gap.Power.Rotations.Front.error_reversed
#check BGT.Gap.Power.Rotations.Front.turn_first
#print axioms BGT.Gap.Power.Rotations.Front.turn_first
#check BGT.Gap.Power.Rotations.Front.turn_pair
#print axioms BGT.Gap.Power.Rotations.Front.turn_pair
#check BGT.Gap.Power.Rotations.Front.near_positive
#print axioms BGT.Gap.Power.Rotations.Front.near_positive
#check BGT.Gap.Power.Rotations.Front.turn_lower
#print axioms BGT.Gap.Power.Rotations.Front.turn_lower
#check BGT.Gap.Power.Rotations.Front.comm_pairing
#print axioms BGT.Gap.Power.Rotations.Front.comm_pairing
#check BGT.Gap.Power.Rotations.Front.error_offset
#print axioms BGT.Gap.Power.Rotations.Front.error_offset
#check BGT.Gap.Power.Rotations.Front.turn_reverse
#print axioms BGT.Gap.Power.Rotations.Front.turn_reverse
#check BGT.Gap.Power.Rotations.Front.turn_word
#print axioms BGT.Gap.Power.Rotations.Front.turn_word
#check BGT.Gap.Power.Rotations.Front.inner_word
#print axioms BGT.Gap.Power.Rotations.Front.inner_word
#check BGT.Gap.Power.Rotations.Front.inner_offset
#print axioms BGT.Gap.Power.Rotations.Front.inner_offset
#check BGT.Gap.Power.Rotations.Front.inner_error
#print axioms BGT.Gap.Power.Rotations.Front.inner_error
#check BGT.Gap.Power.Rotations.Front.OnBall.relax
#print axioms BGT.Gap.Power.Rotations.Front.OnBall.relax
#check BGT.Gap.Power.Rotations.Front.OnBall.mul
#print axioms BGT.Gap.Power.Rotations.Front.OnBall.mul
#check BGT.Gap.Power.Rotations.Front.OnBall.inv
#print axioms BGT.Gap.Power.Rotations.Front.OnBall.inv
#check BGT.Gap.Power.Rotations.Front.OnBall.conj
#print axioms BGT.Gap.Power.Rotations.Front.OnBall.conj
#check BGT.Gap.Power.Rotations.Front.BallWord.relax
#print axioms BGT.Gap.Power.Rotations.Front.BallWord.relax
#check BGT.Gap.Power.Rotations.Front.BallWord.turn
#print axioms BGT.Gap.Power.Rotations.Front.BallWord.turn
#check BGT.Gap.Power.Rotations.Front.OnBall.turn
#print axioms BGT.Gap.Power.Rotations.Front.OnBall.turn
#check BGT.Gap.Power.Rotations.Front.turn_scale
#print axioms BGT.Gap.Power.Rotations.Front.turn_scale
#check BGT.Gap.Power.Rotations.Front.turn_recover
#print axioms BGT.Gap.Power.Rotations.Front.turn_recover
#check BGT.Gap.Power.Rotations.Front.turn_induction
#print axioms BGT.Gap.Power.Rotations.Front.turn_induction
#check BGT.Gap.Power.Rotations.Front.turn_depth
#print axioms BGT.Gap.Power.Rotations.Front.turn_depth
#check BGT.Gap.Power.Rotations.Front.turn_price
#print axioms BGT.Gap.Power.Rotations.Front.turn_price
#check BGT.Gap.Power.Rotations.Front.turn_root
#print axioms BGT.Gap.Power.Rotations.Front.turn_root
#check BGT.Gap.Power.Rotations.Front.near_pair
#print axioms BGT.Gap.Power.Rotations.Front.near_pair
#check BGT.Gap.Power.Rotations.Front.adjoint_test
#print axioms BGT.Gap.Power.Rotations.Front.adjoint_test
#check BGT.Gap.Power.Rotations.Front.adjoint_witness
#print axioms BGT.Gap.Power.Rotations.Front.adjoint_witness
#check BGT.Gap.Power.Rotations.Front.shift_pair
#print axioms BGT.Gap.Power.Rotations.Front.shift_pair
#check BGT.Gap.Power.Rotations.Front.back_op
#print axioms BGT.Gap.Power.Rotations.Front.back_op
#check BGT.Gap.Power.Rotations.Front.adjoint_estimate
#print axioms BGT.Gap.Power.Rotations.Front.adjoint_estimate
#check BGT.Gap.Power.Rotations.Front.pair_fourth
#print axioms BGT.Gap.Power.Rotations.Front.pair_fourth
#check BGT.Gap.Power.Rotations.Front.pair_margin
#print axioms BGT.Gap.Power.Rotations.Front.pair_margin
#check BGT.Gap.Power.Rotations.Front.BallWord.inv
#print axioms BGT.Gap.Power.Rotations.Front.BallWord.inv
#check BGT.Gap.Power.Rotations.Front.BallWord.conj
#print axioms BGT.Gap.Power.Rotations.Front.BallWord.conj
#check BGT.Gap.Power.Rotations.Front.shifted_size
#print axioms BGT.Gap.Power.Rotations.Front.shifted_size
#check BGT.Gap.Power.Rotations.Front.BallWord.near_conjugates
#print axioms BGT.Gap.Power.Rotations.Front.BallWord.near_conjugates
#check BGT.Gap.Power.Rotations.Front.FieldDesign.near_off
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.near_off
#check BGT.Gap.Power.Rotations.Front.FieldDesign.near_both
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.near_both
#check BGT.Gap.Power.Rotations.Front.subtract_columns
#print axioms BGT.Gap.Power.Rotations.Front.subtract_columns
#check BGT.Gap.Power.Rotations.Front.turn_control
#print axioms BGT.Gap.Power.Rotations.Front.turn_control
#check BGT.Gap.Power.Rotations.Front.fixed_ball_margin
#print axioms BGT.Gap.Power.Rotations.Front.fixed_ball_margin
#check BGT.Gap.Power.Rotations.Front.near_span
#print axioms BGT.Gap.Power.Rotations.Front.near_span
#check BGT.Gap.Power.Rotations.Front.FieldData.short_to_law
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.short_to_law
#check BGT.Gap.Power.Rotations.Front.FieldDesign.ball_start
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.ball_start
#check BGT.Gap.Power.Rotations.Front.BallWord.initial
#print axioms BGT.Gap.Power.Rotations.Front.BallWord.initial
#check BGT.Gap.Power.Rotations.Front.FieldDesign.quiet_ball
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.quiet_ball
#check BGT.Gap.Power.Rotations.Front.maximum_net
#print axioms BGT.Gap.Power.Rotations.Front.maximum_net
#check BGT.Gap.Power.Rotations.Front.MaximumNet.cover
#print axioms BGT.Gap.Power.Rotations.Front.MaximumNet.cover
#check BGT.Gap.Power.Rotations.Front.MaximumNet.shift
#print axioms BGT.Gap.Power.Rotations.Front.MaximumNet.shift
#check BGT.Gap.Power.Rotations.Front.good_transitive
#print axioms BGT.Gap.Power.Rotations.Front.good_transitive
#check BGT.Gap.Power.Rotations.Front.rot_entry_shift
#print axioms BGT.Gap.Power.Rotations.Front.rot_entry_shift
#check BGT.Gap.Power.Rotations.Front.finite_rotations
#print axioms BGT.Gap.Power.Rotations.Front.finite_rotations
#check BGT.Gap.Power.Rotations.Front.sign_pair
#print axioms BGT.Gap.Power.Rotations.Front.sign_pair
#check BGT.Gap.Power.Rotations.Front.sign_exp
#print axioms BGT.Gap.Power.Rotations.Front.sign_exp
#check BGT.Gap.Power.Rotations.Front.sign_axis_norm
#print axioms BGT.Gap.Power.Rotations.Front.sign_axis_norm
#check BGT.Gap.Power.Rotations.Front.axis_square
#print axioms BGT.Gap.Power.Rotations.Front.axis_square
#check BGT.Gap.Power.Rotations.Front.sign_axis_exp
#print axioms BGT.Gap.Power.Rotations.Front.sign_axis_exp
#check BGT.Gap.Power.Rotations.Front.sign_space
#print axioms BGT.Gap.Power.Rotations.Front.sign_space
#check BGT.Gap.Power.Rotations.Front.shift_average
#print axioms BGT.Gap.Power.Rotations.Front.shift_average
#check BGT.Gap.Power.Rotations.Front.sphere_average
#print axioms BGT.Gap.Power.Rotations.Front.sphere_average
#check BGT.Gap.Power.Rotations.Front.tilt_coordinate
#print axioms BGT.Gap.Power.Rotations.Front.tilt_coordinate
#check BGT.Gap.Power.Rotations.Front.tilt_test
#print axioms BGT.Gap.Power.Rotations.Front.tilt_test
#check BGT.Gap.Power.Rotations.Front.tilt_energy
#print axioms BGT.Gap.Power.Rotations.Front.tilt_energy
#check BGT.Gap.Power.Rotations.Front.tilt_short
#print axioms BGT.Gap.Power.Rotations.Front.tilt_short
#check BGT.Gap.Power.Rotations.Front.SphereAverage.tilt
#print axioms BGT.Gap.Power.Rotations.Front.SphereAverage.tilt
#check BGT.Gap.Power.Rotations.Front.some_weighted
#print axioms BGT.Gap.Power.Rotations.Front.some_weighted
#check BGT.Gap.Power.Rotations.Front.SphereAverage.select
#print axioms BGT.Gap.Power.Rotations.Front.SphereAverage.select
#check BGT.Gap.Power.Rotations.Front.ProjectionPath.contract
#print axioms BGT.Gap.Power.Rotations.Front.ProjectionPath.contract
#check BGT.Gap.Power.Rotations.Front.ProjectionPath.short
#print axioms BGT.Gap.Power.Rotations.Front.ProjectionPath.short
#check BGT.Gap.Power.Rotations.Front.ProjectionPath.average
#print axioms BGT.Gap.Power.Rotations.Front.ProjectionPath.average
#check BGT.Gap.Power.Rotations.Front.adjoint_tilt
#print axioms BGT.Gap.Power.Rotations.Front.adjoint_tilt
#check BGT.Gap.Power.Rotations.Front.split_tilt
#print axioms BGT.Gap.Power.Rotations.Front.split_tilt
#check BGT.Gap.Power.Rotations.Front.path_energy
#print axioms BGT.Gap.Power.Rotations.Front.path_energy
#check BGT.Gap.Power.Rotations.Front.residual_path
#print axioms BGT.Gap.Power.Rotations.Front.residual_path
#check BGT.Gap.Power.Rotations.Front.mesh_distance
#print axioms BGT.Gap.Power.Rotations.Front.mesh_distance
#check BGT.Gap.Power.Rotations.Front.small_mesh
#print axioms BGT.Gap.Power.Rotations.Front.small_mesh
#check BGT.Gap.Power.Rotations.Front.mesh_contract
#print axioms BGT.Gap.Power.Rotations.Front.mesh_contract
#check BGT.Gap.Power.Rotations.Front.unit_witness
#print axioms BGT.Gap.Power.Rotations.Front.unit_witness
#check BGT.Gap.Power.Rotations.Front.mesh_witness
#print axioms BGT.Gap.Power.Rotations.Front.mesh_witness
#check BGT.Gap.Power.Rotations.Front.mesh_rate
#print axioms BGT.Gap.Power.Rotations.Front.mesh_rate
#check BGT.Gap.Power.Rotations.Front.thin_moment
#print axioms BGT.Gap.Power.Rotations.Front.thin_moment
#check BGT.Gap.Power.Rotations.Front.mesh_lower
#print axioms BGT.Gap.Power.Rotations.Front.mesh_lower
#check BGT.Gap.Power.Rotations.Front.mesh_sum
#print axioms BGT.Gap.Power.Rotations.Front.mesh_sum
#check BGT.Gap.Power.Rotations.Front.ProjectionPath.tail
#print axioms BGT.Gap.Power.Rotations.Front.ProjectionPath.tail
#check BGT.Gap.Power.Rotations.Front.prod_test
#print axioms BGT.Gap.Power.Rotations.Front.prod_test
#check BGT.Gap.Power.Rotations.Front.prod_move
#print axioms BGT.Gap.Power.Rotations.Front.prod_move
#check BGT.Gap.Power.Rotations.Front.stable_basic
#print axioms BGT.Gap.Power.Rotations.Front.stable_basic
#check BGT.Gap.Power.Rotations.Front.prod_after
#print axioms BGT.Gap.Power.Rotations.Front.prod_after
#check BGT.Gap.Power.Rotations.Front.StableTest.after
#print axioms BGT.Gap.Power.Rotations.Front.StableTest.after
#check BGT.Gap.Power.Rotations.Front.StableTest.before
#print axioms BGT.Gap.Power.Rotations.Front.StableTest.before
#check BGT.Gap.Power.Rotations.Front.StableTest.mul
#print axioms BGT.Gap.Power.Rotations.Front.StableTest.mul
#check BGT.Gap.Power.Rotations.Front.StableTest.weaken
#print axioms BGT.Gap.Power.Rotations.Front.StableTest.weaken
#check BGT.Gap.Power.Rotations.Front.StableTest.poly
#print axioms BGT.Gap.Power.Rotations.Front.StableTest.poly
#check BGT.Gap.Power.Rotations.Front.mean_atoms
#print axioms BGT.Gap.Power.Rotations.Front.mean_atoms
#check BGT.Gap.Power.Rotations.Front.mixed_laws
#print axioms BGT.Gap.Power.Rotations.Front.mixed_laws
#check BGT.Gap.Power.Rotations.Front.absorb_test
#print axioms BGT.Gap.Power.Rotations.Front.absorb_test
#check BGT.Gap.Power.Rotations.Front.StableTest.transfer
#print axioms BGT.Gap.Power.Rotations.Front.StableTest.transfer
#check BGT.Gap.Power.Rotations.Front.travel_law
#print axioms BGT.Gap.Power.Rotations.Front.travel_law
#check BGT.Gap.Power.Rotations.Front.TravelLaw.path
#print axioms BGT.Gap.Power.Rotations.Front.TravelLaw.path
#check BGT.Gap.Power.Rotations.Front.height_cast
#print axioms BGT.Gap.Power.Rotations.Front.height_cast
#check BGT.Gap.Power.Rotations.Front.height_pos
#print axioms BGT.Gap.Power.Rotations.Front.height_pos
#check BGT.Gap.Power.Rotations.Front.height_le
#print axioms BGT.Gap.Power.Rotations.Front.height_le
#check BGT.Gap.Power.Rotations.Front.height_raise
#print axioms BGT.Gap.Power.Rotations.Front.height_raise
#check BGT.Gap.Power.Rotations.Front.height_poly
#print axioms BGT.Gap.Power.Rotations.Front.height_poly
#check BGT.Gap.Power.Rotations.Front.window_mono
#print axioms BGT.Gap.Power.Rotations.Front.window_mono
#check BGT.Gap.Power.Rotations.Front.window_mul
#print axioms BGT.Gap.Power.Rotations.Front.window_mul
#check BGT.Gap.Power.Rotations.Front.window_base
#print axioms BGT.Gap.Power.Rotations.Front.window_base
#check BGT.Gap.Power.Rotations.Front.travel_small
#print axioms BGT.Gap.Power.Rotations.Front.travel_small
#check BGT.Gap.Power.Rotations.Front.travel_accuracy
#print axioms BGT.Gap.Power.Rotations.Front.travel_accuracy
#check BGT.Gap.Power.Rotations.Front.travel_span
#print axioms BGT.Gap.Power.Rotations.Front.travel_span
#check BGT.Gap.Power.Rotations.Front.travel_atoms
#print axioms BGT.Gap.Power.Rotations.Front.travel_atoms
#check BGT.Gap.Power.Rotations.Front.TravelLaw.weaken
#print axioms BGT.Gap.Power.Rotations.Front.TravelLaw.weaken
#check BGT.Gap.Power.Rotations.Front.FieldDesign.travel
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.travel
#check BGT.Gap.Power.Rotations.Front.tail_trace_data
#print axioms BGT.Gap.Power.Rotations.Front.tail_trace_data
#check BGT.Gap.Power.Rotations.Front.tail_trace_bounds
#print axioms BGT.Gap.Power.Rotations.Front.tail_trace_bounds
#check BGT.Gap.Power.Rotations.Front.tail_trace_lower
#print axioms BGT.Gap.Power.Rotations.Front.tail_trace_lower
#check BGT.Gap.Power.Rotations.Front.cross_short
#print axioms BGT.Gap.Power.Rotations.Front.cross_short
#check BGT.Gap.Power.Rotations.Front.cross_test
#print axioms BGT.Gap.Power.Rotations.Front.cross_test
#check BGT.Gap.Power.Rotations.Front.gauge_test
#print axioms BGT.Gap.Power.Rotations.Front.gauge_test
#check BGT.Gap.Power.Rotations.Front.charged_test
#print axioms BGT.Gap.Power.Rotations.Front.charged_test
#check BGT.Gap.Power.Rotations.Front.charged_pos
#print axioms BGT.Gap.Power.Rotations.Front.charged_pos
#check BGT.Gap.Power.Rotations.Front.charged_pay
#print axioms BGT.Gap.Power.Rotations.Front.charged_pay
#check BGT.Gap.Power.Rotations.Front.charged_bound
#print axioms BGT.Gap.Power.Rotations.Front.charged_bound
#check BGT.Gap.Power.Rotations.Front.charged_low
#print axioms BGT.Gap.Power.Rotations.Front.charged_low
#check BGT.Gap.Power.Rotations.Front.draw_weights
#print axioms BGT.Gap.Power.Rotations.Front.draw_weights
#check BGT.Gap.Power.Rotations.Front.weights_total
#print axioms BGT.Gap.Power.Rotations.Front.weights_total
#check BGT.Gap.Power.Rotations.Front.shift_first
#print axioms BGT.Gap.Power.Rotations.Front.shift_first
#check BGT.Gap.Power.Rotations.Front.rare_bound
#print axioms BGT.Gap.Power.Rotations.Front.rare_bound
#check BGT.Gap.Power.Rotations.Front.draw_pay
#print axioms BGT.Gap.Power.Rotations.Front.draw_pay
#check BGT.Gap.Power.Rotations.Front.draw_shift
#print axioms BGT.Gap.Power.Rotations.Front.draw_shift
#check BGT.Gap.Power.Rotations.Front.draw_absorb
#print axioms BGT.Gap.Power.Rotations.Front.draw_absorb
#check BGT.Gap.Power.Rotations.Front.weight_price
#print axioms BGT.Gap.Power.Rotations.Front.weight_price
#check BGT.Gap.Power.Rotations.Front.travel_margin
#print axioms BGT.Gap.Power.Rotations.Front.travel_margin
#check BGT.Gap.Power.Rotations.Front.tail_margin
#print axioms BGT.Gap.Power.Rotations.Front.tail_margin
#check BGT.Gap.Power.Rotations.Front.tilt_window
#print axioms BGT.Gap.Power.Rotations.Front.tilt_window
#check BGT.Gap.Power.Rotations.Front.FieldDesign.weighted
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.weighted
#check BGT.Gap.Power.Rotations.Front.NormalWord.conj
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.conj
#check BGT.Gap.Power.Rotations.Front.NormalWord.mono
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.mono
#check BGT.Gap.Power.Rotations.Front.NormalWord.turn
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.turn
#check BGT.Gap.Power.Rotations.Front.NormalWord.mem
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.mem
#check BGT.Gap.Power.Rotations.Front.NormalWord.test
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.test
#check BGT.Gap.Power.Rotations.Front.NormalWord.lift
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.lift
#check BGT.Gap.Power.Rotations.Front.NormalWord.back
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.back
#check BGT.Gap.Power.Rotations.Front.quiet_motion
#print axioms BGT.Gap.Power.Rotations.Front.quiet_motion
#check BGT.Gap.Power.Rotations.Front.NormalWord.action
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.action
#check BGT.Gap.Power.Rotations.Front.NormalWord.residual
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.residual
#check BGT.Gap.Power.Rotations.Front.offset_two
#print axioms BGT.Gap.Power.Rotations.Front.offset_two
#check BGT.Gap.Power.Rotations.Front.NormalWord.thin
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.thin
#check BGT.Gap.Power.Rotations.Front.scalar_one
#print axioms BGT.Gap.Power.Rotations.Front.scalar_one
#check BGT.Gap.Power.Rotations.Front.offset_energy
#print axioms BGT.Gap.Power.Rotations.Front.offset_energy
#check BGT.Gap.Power.Rotations.Front.uniform_move
#print axioms BGT.Gap.Power.Rotations.Front.uniform_move
#check BGT.Gap.Power.Rotations.Front.small_direction
#print axioms BGT.Gap.Power.Rotations.Front.small_direction
#check BGT.Gap.Power.Rotations.Front.mixed_direction
#print axioms BGT.Gap.Power.Rotations.Front.mixed_direction
#check BGT.Gap.Power.Rotations.Front.peak_motion
#print axioms BGT.Gap.Power.Rotations.Front.peak_motion
#check BGT.Gap.Power.Rotations.Front.PeakMotion.attain
#print axioms BGT.Gap.Power.Rotations.Front.PeakMotion.attain
#check BGT.Gap.Power.Rotations.Front.offset_back
#print axioms BGT.Gap.Power.Rotations.Front.offset_back
#check BGT.Gap.Power.Rotations.Front.PeakMotion.back
#print axioms BGT.Gap.Power.Rotations.Front.PeakMotion.back
#check BGT.Gap.Power.Rotations.Front.back_hs
#print axioms BGT.Gap.Power.Rotations.Front.back_hs
#check BGT.Gap.Power.Rotations.Front.offset_hs
#print axioms BGT.Gap.Power.Rotations.Front.offset_hs
#check BGT.Gap.Power.Rotations.Front.PeakMotion.project
#print axioms BGT.Gap.Power.Rotations.Front.PeakMotion.project
#check BGT.Gap.Power.Rotations.Front.NormalWord.spread
#print axioms BGT.Gap.Power.Rotations.Front.NormalWord.spread
#check BGT.Gap.Power.Rotations.Front.hs_left
#print axioms BGT.Gap.Power.Rotations.Front.hs_left
#check BGT.Gap.Power.Rotations.Front.hs_right
#print axioms BGT.Gap.Power.Rotations.Front.hs_right
#check BGT.Gap.Power.Rotations.Front.hs_pair
#print axioms BGT.Gap.Power.Rotations.Front.hs_pair
#check BGT.Gap.Power.Rotations.Front.energy_reverse
#print axioms BGT.Gap.Power.Rotations.Front.energy_reverse
#check BGT.Gap.Power.Rotations.Front.height_const
#print axioms BGT.Gap.Power.Rotations.Front.height_const
#check BGT.Gap.Power.Rotations.Front.height_factor
#print axioms BGT.Gap.Power.Rotations.Front.height_factor
#check BGT.Gap.Power.Rotations.Front.window_add
#print axioms BGT.Gap.Power.Rotations.Front.window_add
#check BGT.Gap.Power.Rotations.Front.normal_span
#print axioms BGT.Gap.Power.Rotations.Front.normal_span
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_long
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_long
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_test
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_test
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_ball
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_ball
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_columns
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_columns
#check BGT.Gap.Power.Rotations.Front.inv_step
#print axioms BGT.Gap.Power.Rotations.Front.inv_step
#check BGT.Gap.Power.Rotations.Front.inv_gap
#print axioms BGT.Gap.Power.Rotations.Front.inv_gap
#check BGT.Gap.Power.Rotations.Front.inv_fee
#print axioms BGT.Gap.Power.Rotations.Front.inv_fee
#check BGT.Gap.Power.Rotations.Front.inv_const
#print axioms BGT.Gap.Power.Rotations.Front.inv_const
#check BGT.Gap.Power.Rotations.Front.inv_count
#print axioms BGT.Gap.Power.Rotations.Front.inv_count
#check BGT.Gap.Power.Rotations.Front.six_tiny
#print axioms BGT.Gap.Power.Rotations.Front.six_tiny
#check BGT.Gap.Power.Rotations.Front.normal_margin
#print axioms BGT.Gap.Power.Rotations.Front.normal_margin
#check BGT.Gap.Power.Rotations.Front.normal_residual
#print axioms BGT.Gap.Power.Rotations.Front.normal_residual
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_energy
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_energy
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_commute
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_commute
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_good
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_good
#check BGT.Gap.Power.Rotations.Front.offset_reverse
#print axioms BGT.Gap.Power.Rotations.Front.offset_reverse
#check BGT.Gap.Power.Rotations.Front.offset_product
#print axioms BGT.Gap.Power.Rotations.Front.offset_product
#check BGT.Gap.Power.Rotations.Front.cross_product
#print axioms BGT.Gap.Power.Rotations.Front.cross_product
#check BGT.Gap.Power.Rotations.Front.cross_good
#print axioms BGT.Gap.Power.Rotations.Front.cross_good
#check BGT.Gap.Power.Rotations.Front.adjoint_point
#print axioms BGT.Gap.Power.Rotations.Front.adjoint_point
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_average
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_average
#check BGT.Gap.Power.Rotations.Front.TravelLaw.pair
#print axioms BGT.Gap.Power.Rotations.Front.TravelLaw.pair
#check BGT.Gap.Power.Rotations.Front.TravelLaw.fourth
#print axioms BGT.Gap.Power.Rotations.Front.TravelLaw.fourth
#check BGT.Gap.Power.Rotations.Front.dim_fee
#print axioms BGT.Gap.Power.Rotations.Front.dim_fee
#check BGT.Gap.Power.Rotations.Front.normal_fourth_price
#print axioms BGT.Gap.Power.Rotations.Front.normal_fourth_price
#check BGT.Gap.Power.Rotations.Front.normal_commute_price
#print axioms BGT.Gap.Power.Rotations.Front.normal_commute_price
#check BGT.Gap.Power.Rotations.Front.hs_inv
#print axioms BGT.Gap.Power.Rotations.Front.hs_inv
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_off
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_off
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_both
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_both
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_spread
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_spread
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normal_upgrade
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normal_upgrade
#check BGT.Gap.Power.Rotations.Front.FieldDesign.normalized_gap
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.normalized_gap
#check BGT.Gap.Power.Rotations.Front.line_control
#print axioms BGT.Gap.Power.Rotations.Front.line_control
#check BGT.Gap.Power.Rotations.Front.hs_columns
#print axioms BGT.Gap.Power.Rotations.Front.hs_columns
#check BGT.Gap.Power.Rotations.Front.recover_columns
#print axioms BGT.Gap.Power.Rotations.Front.recover_columns
#check BGT.Gap.Power.Rotations.Front.AtMost.weaken
#print axioms BGT.Gap.Power.Rotations.Front.AtMost.weaken
#check BGT.Gap.Power.Rotations.Front.AtMost.mul
#print axioms BGT.Gap.Power.Rotations.Front.AtMost.mul
#check BGT.Gap.Power.Rotations.Front.AtMost.inv
#print axioms BGT.Gap.Power.Rotations.Front.AtMost.inv
#check BGT.Gap.Power.Rotations.Front.AtMost.one
#print axioms BGT.Gap.Power.Rotations.Front.AtMost.one
#check BGT.Gap.Power.Rotations.Front.shift_distance
#print axioms BGT.Gap.Power.Rotations.Front.shift_distance
#check BGT.Gap.Power.Rotations.Front.hs_left_op
#print axioms BGT.Gap.Power.Rotations.Front.hs_left_op
#check BGT.Gap.Power.Rotations.Front.shift_hs
#print axioms BGT.Gap.Power.Rotations.Front.shift_hs
#check BGT.Gap.Power.Rotations.Front.relative_hs
#print axioms BGT.Gap.Power.Rotations.Front.relative_hs
#check BGT.Gap.Power.Rotations.Front.line_records
#print axioms BGT.Gap.Power.Rotations.Front.line_records
#check BGT.Gap.Power.Rotations.Front.line_cost
#print axioms BGT.Gap.Power.Rotations.Front.line_cost
#check BGT.Gap.Power.Rotations.Front.FieldDesign.code_pair
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.code_pair
#check BGT.Gap.Power.Rotations.Front.FieldDesign.local_count
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.local_count
#check BGT.Gap.Power.Rotations.Front.hs_scale
#print axioms BGT.Gap.Power.Rotations.Front.hs_scale
#check BGT.Gap.Power.Rotations.Front.FieldDesign.code_extract
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.code_extract
#check BGT.Gap.Power.Rotations.Front.AtMost.letter
#print axioms BGT.Gap.Power.Rotations.Front.AtMost.letter
#check BGT.Gap.Power.Rotations.Front.FieldDesign.initial
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.initial
#check BGT.Gap.Power.Rotations.Front.gram_collision
#print axioms BGT.Gap.Power.Rotations.Front.gram_collision
#check BGT.Gap.Power.Rotations.Front.orbit_inner
#print axioms BGT.Gap.Power.Rotations.Front.orbit_inner
#check BGT.Gap.Power.Rotations.Front.orbit_collision
#print axioms BGT.Gap.Power.Rotations.Front.orbit_collision
#check BGT.Gap.Power.Rotations.Front.diff_turn
#print axioms BGT.Gap.Power.Rotations.Front.diff_turn
#check BGT.Gap.Power.Rotations.Front.residual_step
#print axioms BGT.Gap.Power.Rotations.Front.residual_step
#check BGT.Gap.Power.Rotations.Front.residual_single
#print axioms BGT.Gap.Power.Rotations.Front.residual_single
#check BGT.Gap.Power.Rotations.Front.turn_residual_norm
#print axioms BGT.Gap.Power.Rotations.Front.turn_residual_norm
#check BGT.Gap.Power.Rotations.Front.diff_trace
#print axioms BGT.Gap.Power.Rotations.Front.diff_trace
#check BGT.Gap.Power.Rotations.Front.residual_trace
#print axioms BGT.Gap.Power.Rotations.Front.residual_trace
#check BGT.Gap.Power.Rotations.Front.turn_correlation
#print axioms BGT.Gap.Power.Rotations.Front.turn_correlation
#check BGT.Gap.Power.Rotations.Front.turn_collision
#print axioms BGT.Gap.Power.Rotations.Front.turn_collision
#check BGT.Gap.Power.Rotations.Front.turn_absorb
#print axioms BGT.Gap.Power.Rotations.Front.turn_absorb
#check BGT.Gap.Power.Rotations.Front.FieldDesign.turn_tiny
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.turn_tiny
#check BGT.Gap.Power.Rotations.Front.cos_diag_inner
#print axioms BGT.Gap.Power.Rotations.Front.cos_diag_inner
#check BGT.Gap.Power.Rotations.Front.rotate_pair
#print axioms BGT.Gap.Power.Rotations.Front.rotate_pair
#check BGT.Gap.Power.Rotations.Front.rotate_cosine
#print axioms BGT.Gap.Power.Rotations.Front.rotate_cosine
#check BGT.Gap.Power.Rotations.Front.double_cos_op
#print axioms BGT.Gap.Power.Rotations.Front.double_cos_op
#check BGT.Gap.Power.Rotations.Front.cosine_double
#print axioms BGT.Gap.Power.Rotations.Front.cosine_double
#check BGT.Gap.Power.Rotations.Front.cos_kernel_pos
#print axioms BGT.Gap.Power.Rotations.Front.cos_kernel_pos
#check BGT.Gap.Power.Rotations.Front.cos_kernel_diag
#print axioms BGT.Gap.Power.Rotations.Front.cos_kernel_diag
#check BGT.Gap.Power.Rotations.Front.cosine_compare
#print axioms BGT.Gap.Power.Rotations.Front.cosine_compare
#check BGT.Gap.Power.Rotations.Front.cos_kernel_near
#print axioms BGT.Gap.Power.Rotations.Front.cos_kernel_near
#check BGT.Gap.Power.Rotations.Front.cos_weight_unit
#print axioms BGT.Gap.Power.Rotations.Front.cos_weight_unit
#check BGT.Gap.Power.Rotations.Front.cos_weight_sum
#print axioms BGT.Gap.Power.Rotations.Front.cos_weight_sum
#check BGT.Gap.Power.Rotations.Front.cos_projected
#print axioms BGT.Gap.Power.Rotations.Front.cos_projected
#check BGT.Gap.Power.Rotations.Front.cos_weight_power
#print axioms BGT.Gap.Power.Rotations.Front.cos_weight_power
#check BGT.Gap.Power.Rotations.Front.lag_part
#print axioms BGT.Gap.Power.Rotations.Front.lag_part
#check BGT.Gap.Power.Rotations.Front.lag_both
#print axioms BGT.Gap.Power.Rotations.Front.lag_both
#check BGT.Gap.Power.Rotations.Front.lag_total
#print axioms BGT.Gap.Power.Rotations.Front.lag_total
#check BGT.Gap.Power.Rotations.Front.swap_double
#print axioms BGT.Gap.Power.Rotations.Front.swap_double
#check BGT.Gap.Power.Rotations.Front.cos_energy
#print axioms BGT.Gap.Power.Rotations.Front.cos_energy
#check BGT.Gap.Power.Rotations.Front.cut_close
#print axioms BGT.Gap.Power.Rotations.Front.cut_close
#check BGT.Gap.Power.Rotations.Front.spec_near
#print axioms BGT.Gap.Power.Rotations.Front.spec_near
#check BGT.Gap.Power.Rotations.Front.spec_apart
#print axioms BGT.Gap.Power.Rotations.Front.spec_apart
#check BGT.Gap.Power.Rotations.Front.band_mem
#print axioms BGT.Gap.Power.Rotations.Front.band_mem
#check BGT.Gap.Power.Rotations.Front.band_point
#print axioms BGT.Gap.Power.Rotations.Front.band_point
#check BGT.Gap.Power.Rotations.Front.band_id_bound
#print axioms BGT.Gap.Power.Rotations.Front.band_id_bound
#check BGT.Gap.Power.Rotations.Front.band_mass_sum
#print axioms BGT.Gap.Power.Rotations.Front.band_mass_sum
#check BGT.Gap.Power.Rotations.Front.band_card_sum
#print axioms BGT.Gap.Power.Rotations.Front.band_card_sum
#check BGT.Gap.Power.Rotations.Front.band_loss_iff
#print axioms BGT.Gap.Power.Rotations.Front.band_loss_iff
#check BGT.Gap.Power.Rotations.Front.band_loss_sum
#print axioms BGT.Gap.Power.Rotations.Front.band_loss_sum
#check BGT.Gap.Power.Rotations.Front.band_pay
#print axioms BGT.Gap.Power.Rotations.Front.band_pay
#check BGT.Gap.Power.Rotations.Front.band_pay_total
#print axioms BGT.Gap.Power.Rotations.Front.band_pay_total
#check BGT.Gap.Power.Rotations.Front.band_pay_trace
#print axioms BGT.Gap.Power.Rotations.Front.band_pay_trace
#check BGT.Gap.Power.Rotations.Front.band_square_cost
#print axioms BGT.Gap.Power.Rotations.Front.band_square_cost
#check BGT.Gap.Power.Rotations.Front.band_square_trace
#print axioms BGT.Gap.Power.Rotations.Front.band_square_trace
#check BGT.Gap.Power.Rotations.Front.band_trace_square
#print axioms BGT.Gap.Power.Rotations.Front.band_trace_square
#check BGT.Gap.Power.Rotations.Front.band_loss_bound
#print axioms BGT.Gap.Power.Rotations.Front.band_loss_bound
#check BGT.Gap.Power.Rotations.Front.angle_band_near
#print axioms BGT.Gap.Power.Rotations.Front.angle_band_near
#check BGT.Gap.Power.Rotations.Front.angle_band_loss
#print axioms BGT.Gap.Power.Rotations.Front.angle_band_loss
#check BGT.Gap.Power.Rotations.Front.band_dimension
#print axioms BGT.Gap.Power.Rotations.Front.band_dimension
#check BGT.Gap.Power.Rotations.Front.band_separation
#print axioms BGT.Gap.Power.Rotations.Front.band_separation
#check BGT.Gap.Power.Rotations.Front.band_correct
#print axioms BGT.Gap.Power.Rotations.Front.band_correct
#check BGT.Gap.Power.Rotations.Front.band_cos_comm
#print axioms BGT.Gap.Power.Rotations.Front.band_cos_comm
#check BGT.Gap.Power.Rotations.Front.band_comm
#print axioms BGT.Gap.Power.Rotations.Front.band_comm
#check BGT.Gap.Power.Rotations.Front.Tracks.inv
#print axioms BGT.Gap.Power.Rotations.Front.Tracks.inv
#check BGT.Gap.Power.Rotations.Front.Tracks.mul
#print axioms BGT.Gap.Power.Rotations.Front.Tracks.mul
#check BGT.Gap.Power.Rotations.Front.Tracks.increase
#print axioms BGT.Gap.Power.Rotations.Front.Tracks.increase
#check BGT.Gap.Power.Rotations.Front.Tracks.id
#print axioms BGT.Gap.Power.Rotations.Front.Tracks.id
#check BGT.Gap.Power.Rotations.Front.cell_small
#print axioms BGT.Gap.Power.Rotations.Front.cell_small
#check BGT.Gap.Power.Rotations.Front.small_band_action
#print axioms BGT.Gap.Power.Rotations.Front.small_band_action
#check BGT.Gap.Power.Rotations.Front.conjugate_distance
#print axioms BGT.Gap.Power.Rotations.Front.conjugate_distance
#check BGT.Gap.Power.Rotations.Front.FieldDesign.cell_action
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.cell_action
#check BGT.Gap.Power.Rotations.Front.band_axis
#print axioms BGT.Gap.Power.Rotations.Front.band_axis
#check BGT.Gap.Power.Rotations.Front.band_orthogonal
#print axioms BGT.Gap.Power.Rotations.Front.band_orthogonal
#check BGT.Gap.Power.Rotations.Front.down_orthogonal
#print axioms BGT.Gap.Power.Rotations.Front.down_orthogonal
#check BGT.Gap.Power.Rotations.Front.band_vanish
#print axioms BGT.Gap.Power.Rotations.Front.band_vanish
#check BGT.Gap.Power.Rotations.Front.band_op_on
#print axioms BGT.Gap.Power.Rotations.Front.band_op_on
#check BGT.Gap.Power.Rotations.Front.band_op_mul
#print axioms BGT.Gap.Power.Rotations.Front.band_op_mul
#check BGT.Gap.Power.Rotations.Front.band_op_one
#print axioms BGT.Gap.Power.Rotations.Front.band_op_one
#check BGT.Gap.Power.Rotations.Front.band_op_rev
#print axioms BGT.Gap.Power.Rotations.Front.band_op_rev
#check BGT.Gap.Power.Rotations.Front.chart_sub
#print axioms BGT.Gap.Power.Rotations.Front.chart_sub
#check BGT.Gap.Power.Rotations.Front.mag_chart
#print axioms BGT.Gap.Power.Rotations.Front.mag_chart
#check BGT.Gap.Power.Rotations.Front.chart_surj
#print axioms BGT.Gap.Power.Rotations.Front.chart_surj
#check BGT.Gap.Power.Rotations.Front.row_action
#print axioms BGT.Gap.Power.Rotations.Front.row_action
#check BGT.Gap.Power.Rotations.Front.row_mul
#print axioms BGT.Gap.Power.Rotations.Front.row_mul
#check BGT.Gap.Power.Rotations.Front.row_one
#print axioms BGT.Gap.Power.Rotations.Front.row_one
#check BGT.Gap.Power.Rotations.Front.row_reverse
#print axioms BGT.Gap.Power.Rotations.Front.row_reverse
#check BGT.Gap.Power.Rotations.Front.chart_axis
#print axioms BGT.Gap.Power.Rotations.Front.chart_axis
#check BGT.Gap.Power.Rotations.Front.motion_chart
#print axioms BGT.Gap.Power.Rotations.Front.motion_chart
#check BGT.Gap.Power.Rotations.Front.motion_stable
#print axioms BGT.Gap.Power.Rotations.Front.motion_stable
#check BGT.Gap.Power.Rotations.Front.band_distance_up
#print axioms BGT.Gap.Power.Rotations.Front.band_distance_up
#check BGT.Gap.Power.Rotations.Front.band_distance_low
#print axioms BGT.Gap.Power.Rotations.Front.band_distance_low
#check BGT.Gap.Power.Rotations.Front.motion_norm
#print axioms BGT.Gap.Power.Rotations.Front.motion_norm
#check BGT.Gap.Power.Rotations.Front.motion_restrict
#print axioms BGT.Gap.Power.Rotations.Front.motion_restrict
#check BGT.Gap.Power.Rotations.Front.motion_square
#print axioms BGT.Gap.Power.Rotations.Front.motion_square
#check BGT.Gap.Power.Rotations.Front.image_word
#print axioms BGT.Gap.Power.Rotations.Front.image_word
#check BGT.Gap.Power.Rotations.Front.image_apart
#print axioms BGT.Gap.Power.Rotations.Front.image_apart
#check BGT.Gap.Power.Rotations.Front.image_step
#print axioms BGT.Gap.Power.Rotations.Front.image_step
#check BGT.Gap.Power.Rotations.Front.one_band_step
#print axioms BGT.Gap.Power.Rotations.Front.one_band_step
#check BGT.Gap.Power.Rotations.Front.BandPlan.miss
#print axioms BGT.Gap.Power.Rotations.Front.BandPlan.miss
#check BGT.Gap.Power.Rotations.Front.BandPlan.ascend
#print axioms BGT.Gap.Power.Rotations.Front.BandPlan.ascend
#check BGT.Gap.Power.Rotations.Front.Tracks.norm
#print axioms BGT.Gap.Power.Rotations.Front.Tracks.norm
#check BGT.Gap.Power.Rotations.Front.matrix_compare
#print axioms BGT.Gap.Power.Rotations.Front.matrix_compare
#check BGT.Gap.Power.Rotations.Front.hs_compare
#print axioms BGT.Gap.Power.Rotations.Front.hs_compare
#check BGT.Gap.Power.Rotations.Front.HasLifts.pow
#print axioms BGT.Gap.Power.Rotations.Front.HasLifts.pow
#check BGT.Gap.Power.Rotations.Front.HasLifts.sym
#print axioms BGT.Gap.Power.Rotations.Front.HasLifts.sym
#check BGT.Gap.Power.Rotations.Front.BandPlan.span_pos
#print axioms BGT.Gap.Power.Rotations.Front.BandPlan.span_pos
#check BGT.Gap.Power.Rotations.Front.cell_total_length
#print axioms BGT.Gap.Power.Rotations.Front.cell_total_length
#check BGT.Gap.Power.Rotations.Front.cell_correction
#print axioms BGT.Gap.Power.Rotations.Front.cell_correction
#check BGT.Gap.Power.Rotations.Front.BandPlan.FitsCell.diameter
#print axioms BGT.Gap.Power.Rotations.Front.BandPlan.FitsCell.diameter
#check BGT.Gap.Power.Rotations.Front.FieldDesign.band_cap
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.band_cap
#check BGT.Gap.Power.Rotations.Front.reverse_in
#print axioms BGT.Gap.Power.Rotations.Front.reverse_in
#check BGT.Gap.Power.Rotations.Front.corrected_separation
#print axioms BGT.Gap.Power.Rotations.Front.corrected_separation
#check BGT.Gap.Power.Rotations.Front.FieldDesign.band_packing
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.band_packing
#check BGT.Gap.Power.Rotations.Front.FieldDesign.cell_count
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.cell_count
#check BGT.Gap.Power.Rotations.Front.FieldDesign.cell_net
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.cell_net
#check BGT.Gap.Power.Rotations.Front.bands_from_powers
#print axioms BGT.Gap.Power.Rotations.Front.bands_from_powers
#check BGT.Gap.Power.Rotations.Front.FieldDesign.many_conjugates
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.many_conjugates
#check BGT.Gap.Power.Rotations.Front.round_grid
#print axioms BGT.Gap.Power.Rotations.Front.round_grid
#check BGT.Gap.Power.Rotations.Front.grid_lower
#print axioms BGT.Gap.Power.Rotations.Front.grid_lower
#check BGT.Gap.Power.Rotations.Front.cover_weaken
#print axioms BGT.Gap.Power.Rotations.Front.cover_weaken
#check BGT.Gap.Power.Rotations.Front.price_array
#print axioms BGT.Gap.Power.Rotations.Front.price_array
#check BGT.Gap.Power.Rotations.Front.Earlier.grid
#print axioms BGT.Gap.Power.Rotations.Front.Earlier.grid
#check BGT.Gap.Power.Rotations.Front.Prior.grid
#print axioms BGT.Gap.Power.Rotations.Front.Prior.grid
#check BGT.Gap.Power.Rotations.Front.poly_log_cutoff
#print axioms BGT.Gap.Power.Rotations.Front.poly_log_cutoff
#check BGT.Gap.Power.Rotations.Front.probe_cutoff
#print axioms BGT.Gap.Power.Rotations.Front.probe_cutoff
#check BGT.Gap.Power.Rotations.Front.probe_degree
#print axioms BGT.Gap.Power.Rotations.Front.probe_degree
#check BGT.Gap.Power.Rotations.Front.probe_depth
#print axioms BGT.Gap.Power.Rotations.Front.probe_depth
#check BGT.Gap.Power.Rotations.Front.probe_enough
#print axioms BGT.Gap.Power.Rotations.Front.probe_enough
#check BGT.Gap.Power.Rotations.Front.probe_pulse
#print axioms BGT.Gap.Power.Rotations.Front.probe_pulse
#check BGT.Gap.Power.Rotations.Front.ProbeSpace.large
#print axioms BGT.Gap.Power.Rotations.Front.ProbeSpace.large
#check BGT.Gap.Power.Rotations.Front.grid_count_le
#print axioms BGT.Gap.Power.Rotations.Front.grid_count_le
#check BGT.Gap.Power.Rotations.Front.grid_bound
#print axioms BGT.Gap.Power.Rotations.Front.grid_bound
#check BGT.Gap.Power.Rotations.Front.grid_last_base
#print axioms BGT.Gap.Power.Rotations.Front.grid_last_base
#check BGT.Gap.Power.Rotations.Front.grid_overhead
#print axioms BGT.Gap.Power.Rotations.Front.grid_overhead
#check BGT.Gap.Power.Rotations.Front.grid_cost
#print axioms BGT.Gap.Power.Rotations.Front.grid_cost
#check BGT.Gap.Power.Rotations.Front.grid_last
#print axioms BGT.Gap.Power.Rotations.Front.grid_last
#check BGT.Gap.Power.Rotations.Front.grid_shrink
#print axioms BGT.Gap.Power.Rotations.Front.grid_shrink
#check BGT.Gap.Power.Rotations.Front.grid_span
#print axioms BGT.Gap.Power.Rotations.Front.grid_span
#check BGT.Gap.Power.Rotations.Front.grid_fine
#print axioms BGT.Gap.Power.Rotations.Front.grid_fine
#check BGT.Gap.Power.Rotations.Front.grid_macro
#print axioms BGT.Gap.Power.Rotations.Front.grid_macro
#check BGT.Gap.Power.Rotations.Front.grid_precision
#print axioms BGT.Gap.Power.Rotations.Front.grid_precision
#check BGT.Gap.Power.Rotations.Front.grid_fit
#print axioms BGT.Gap.Power.Rotations.Front.grid_fit
#check BGT.Gap.Power.Rotations.Front.grid_radius
#print axioms BGT.Gap.Power.Rotations.Front.grid_radius
#check BGT.Gap.Power.Rotations.Front.grid_numbers
#print axioms BGT.Gap.Power.Rotations.Front.grid_numbers
#check BGT.Gap.Power.Rotations.Front.grid_savings
#print axioms BGT.Gap.Power.Rotations.Front.grid_savings
#check BGT.Gap.Power.Rotations.Front.grid_bits
#print axioms BGT.Gap.Power.Rotations.Front.grid_bits
#check BGT.Gap.Power.Rotations.Front.GridCovers.ready
#print axioms BGT.Gap.Power.Rotations.Front.GridCovers.ready
#check BGT.Gap.Power.Rotations.Front.FieldDesign.grid_count
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.grid_count
#check BGT.Gap.Power.Rotations.Front.band_bill
#print axioms BGT.Gap.Power.Rotations.Front.band_bill
#check BGT.Gap.Power.Rotations.Front.Earlier.middle_bill
#print axioms BGT.Gap.Power.Rotations.Front.Earlier.middle_bill
#check BGT.Gap.Power.Rotations.Front.Prior.long_bill
#print axioms BGT.Gap.Power.Rotations.Front.Prior.long_bill
#check BGT.Gap.Power.Rotations.Front.light_power
#print axioms BGT.Gap.Power.Rotations.Front.light_power
#check BGT.Gap.Power.Rotations.Front.FieldDesign.count_light
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.count_light
#check BGT.Gap.Power.Rotations.Front.FieldDesign.both_counts
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.both_counts
#check BGT.Gap.Power.Rotations.Front.FieldData.counts
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.counts
#check BGT.Gap.Power.Rotations.Front.in_range
#print axioms BGT.Gap.Power.Rotations.Front.in_range
#check BGT.Gap.Power.Rotations.Front.range_one
#print axioms BGT.Gap.Power.Rotations.Front.range_one
#check BGT.Gap.Power.Rotations.Front.range_letter
#print axioms BGT.Gap.Power.Rotations.Front.range_letter
#check BGT.Gap.Power.Rotations.Front.range_le
#print axioms BGT.Gap.Power.Rotations.Front.range_le
#check BGT.Gap.Power.Rotations.Front.range_inv
#print axioms BGT.Gap.Power.Rotations.Front.range_inv
#check BGT.Gap.Power.Rotations.Front.range_mul
#print axioms BGT.Gap.Power.Rotations.Front.range_mul
#check BGT.Gap.Power.Rotations.Front.range_act
#print axioms BGT.Gap.Power.Rotations.Front.range_act
#check BGT.Gap.Power.Rotations.Front.range_pow
#print axioms BGT.Gap.Power.Rotations.Front.range_pow
#check BGT.Gap.Power.Rotations.Front.range_normal
#print axioms BGT.Gap.Power.Rotations.Front.range_normal
#check BGT.Gap.Power.Rotations.Front.best_net
#print axioms BGT.Gap.Power.Rotations.Front.best_net
#check BGT.Gap.Power.Rotations.Front.BestNet.positive
#print axioms BGT.Gap.Power.Rotations.Front.BestNet.positive
#check BGT.Gap.Power.Rotations.Front.range_volume
#print axioms BGT.Gap.Power.Rotations.Front.range_volume
#check BGT.Gap.Power.Rotations.Front.slow_double
#print axioms BGT.Gap.Power.Rotations.Front.slow_double
#check BGT.Gap.Power.Rotations.Front.slow_interval
#print axioms BGT.Gap.Power.Rotations.Front.slow_interval
#check BGT.Gap.Power.Rotations.Front.span_window
#print axioms BGT.Gap.Power.Rotations.Front.span_window
#check BGT.Gap.Power.Rotations.Front.cost_under
#print axioms BGT.Gap.Power.Rotations.Front.cost_under
#check BGT.Gap.Power.Rotations.Front.slow_window
#print axioms BGT.Gap.Power.Rotations.Front.slow_window
#check BGT.Gap.Power.Rotations.Front.BestNet.enough
#print axioms BGT.Gap.Power.Rotations.Front.BestNet.enough
#check BGT.Gap.Power.Rotations.Front.BestNet.ceiling
#print axioms BGT.Gap.Power.Rotations.Front.BestNet.ceiling
#check BGT.Gap.Power.Rotations.Front.FieldDesign.pair
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.pair
#check BGT.Gap.Power.Rotations.Front.slice_gap
#print axioms BGT.Gap.Power.Rotations.Front.slice_gap
#check BGT.Gap.Power.Rotations.Front.axis_orthogonal_op
#print axioms BGT.Gap.Power.Rotations.Front.axis_orthogonal_op
#check BGT.Gap.Power.Rotations.Front.upper_comm
#print axioms BGT.Gap.Power.Rotations.Front.upper_comm
#check BGT.Gap.Power.Rotations.Front.lower_cut
#print axioms BGT.Gap.Power.Rotations.Front.lower_cut
#check BGT.Gap.Power.Rotations.Front.fixed_orthogonal
#print axioms BGT.Gap.Power.Rotations.Front.fixed_orthogonal
#check BGT.Gap.Power.Rotations.Front.screen_exists
#print axioms BGT.Gap.Power.Rotations.Front.screen_exists
#check BGT.Gap.Power.Rotations.Front.Screen.absorb
#print axioms BGT.Gap.Power.Rotations.Front.Screen.absorb
#check BGT.Gap.Power.Rotations.Front.screen_column
#print axioms BGT.Gap.Power.Rotations.Front.screen_column
#check BGT.Gap.Power.Rotations.Front.Screen.transfer
#print axioms BGT.Gap.Power.Rotations.Front.Screen.transfer
#check BGT.Gap.Power.Rotations.Front.side_steps
#print axioms BGT.Gap.Power.Rotations.Front.side_steps
#check BGT.Gap.Power.Rotations.Front.side_length
#print axioms BGT.Gap.Power.Rotations.Front.side_length
#check BGT.Gap.Power.Rotations.Front.side_law
#print axioms BGT.Gap.Power.Rotations.Front.side_law
#check BGT.Gap.Power.Rotations.Front.side_accuracy
#print axioms BGT.Gap.Power.Rotations.Front.side_accuracy
#check BGT.Gap.Power.Rotations.Front.side_price
#print axioms BGT.Gap.Power.Rotations.Front.side_price
#check BGT.Gap.Power.Rotations.Front.Screen.rank
#print axioms BGT.Gap.Power.Rotations.Front.Screen.rank
#check BGT.Gap.Power.Rotations.Front.screen_trace
#print axioms BGT.Gap.Power.Rotations.Front.screen_trace
#check BGT.Gap.Power.Rotations.Front.FieldDesign.shield
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.shield
#check BGT.Gap.Power.Rotations.Front.Shield.trace
#print axioms BGT.Gap.Power.Rotations.Front.Shield.trace
#check BGT.Gap.Power.Rotations.Front.Shield.transfer
#print axioms BGT.Gap.Power.Rotations.Front.Shield.transfer
#check BGT.Gap.Power.Rotations.Front.carryOp_bound
#print axioms BGT.Gap.Power.Rotations.Front.carryOp_bound
#check BGT.Gap.Power.Rotations.Front.carryOp_change
#print axioms BGT.Gap.Power.Rotations.Front.carryOp_change
#check BGT.Gap.Power.Rotations.Front.carryOp_shift
#print axioms BGT.Gap.Power.Rotations.Front.carryOp_shift
#check BGT.Gap.Power.Rotations.Front.carryOp_mean
#print axioms BGT.Gap.Power.Rotations.Front.carryOp_mean
#check BGT.Gap.Power.Rotations.Front.carryOp_fix
#print axioms BGT.Gap.Power.Rotations.Front.carryOp_fix
#check BGT.Gap.Power.Rotations.Front.twirl_contract
#print axioms BGT.Gap.Power.Rotations.Front.twirl_contract
#check BGT.Gap.Power.Rotations.Front.twirl_fix
#print axioms BGT.Gap.Power.Rotations.Front.twirl_fix
#check BGT.Gap.Power.Rotations.Front.twirl_expand
#print axioms BGT.Gap.Power.Rotations.Front.twirl_expand
#check BGT.Gap.Power.Rotations.Front.carry_entry
#print axioms BGT.Gap.Power.Rotations.Front.carry_entry
#check BGT.Gap.Power.Rotations.Front.carry_average
#print axioms BGT.Gap.Power.Rotations.Front.carry_average
#check BGT.Gap.Power.Rotations.Front.LeftMoments.degree_two
#print axioms BGT.Gap.Power.Rotations.Front.LeftMoments.degree_two
#check BGT.Gap.Power.Rotations.Front.mean_carry_close
#print axioms BGT.Gap.Power.Rotations.Front.mean_carry_close
#check BGT.Gap.Power.Rotations.Front.carry_perturb
#print axioms BGT.Gap.Power.Rotations.Front.carry_perturb
#check BGT.Gap.Power.Rotations.Front.FieldDesign.admissible_error
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.admissible_error
#check BGT.Gap.Power.Rotations.Front.line_fit
#print axioms BGT.Gap.Power.Rotations.Front.line_fit
#check BGT.Gap.Power.Rotations.Front.sign_distance
#print axioms BGT.Gap.Power.Rotations.Front.sign_distance
#check BGT.Gap.Power.Rotations.Front.restrict_op
#print axioms BGT.Gap.Power.Rotations.Front.restrict_op
#check BGT.Gap.Power.Rotations.Front.scalar_approx
#print axioms BGT.Gap.Power.Rotations.Front.scalar_approx
#check BGT.Gap.Power.Rotations.Front.comm_shift
#print axioms BGT.Gap.Power.Rotations.Front.comm_shift
#check BGT.Gap.Power.Rotations.Front.Shield.scalar
#print axioms BGT.Gap.Power.Rotations.Front.Shield.scalar
#check BGT.Gap.Power.Rotations.Front.twirl_price
#print axioms BGT.Gap.Power.Rotations.Front.twirl_price
#check BGT.Gap.Power.Rotations.Front.Shield.twirl
#print axioms BGT.Gap.Power.Rotations.Front.Shield.twirl
#check BGT.Gap.Power.Rotations.Front.field_project
#print axioms BGT.Gap.Power.Rotations.Front.field_project
#check BGT.Gap.Power.Rotations.Front.Shield.central
#print axioms BGT.Gap.Power.Rotations.Front.Shield.central
#check BGT.Gap.Power.Rotations.Front.carry_trace
#print axioms BGT.Gap.Power.Rotations.Front.carry_trace
#check BGT.Gap.Power.Rotations.Front.twirl_trace
#print axioms BGT.Gap.Power.Rotations.Front.twirl_trace
#check BGT.Gap.Power.Rotations.Front.carry_sym
#print axioms BGT.Gap.Power.Rotations.Front.carry_sym
#check BGT.Gap.Power.Rotations.Front.twirl_sym
#print axioms BGT.Gap.Power.Rotations.Front.twirl_sym
#check BGT.Gap.Power.Rotations.Front.LineScalar.real
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.real
#check BGT.Gap.Power.Rotations.Front.LineScalar.product_trace
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.product_trace
#check BGT.Gap.Power.Rotations.Front.trace_small_side
#print axioms BGT.Gap.Power.Rotations.Front.trace_small_side
#check BGT.Gap.Power.Rotations.Front.corner_error
#print axioms BGT.Gap.Power.Rotations.Front.corner_error
#check BGT.Gap.Power.Rotations.Front.trace_near
#print axioms BGT.Gap.Power.Rotations.Front.trace_near
#check BGT.Gap.Power.Rotations.Front.trace_factor
#print axioms BGT.Gap.Power.Rotations.Front.trace_factor
#check BGT.Gap.Power.Rotations.Front.projection_lower
#print axioms BGT.Gap.Power.Rotations.Front.projection_lower
#check BGT.Gap.Power.Rotations.Front.Shield.factors
#print axioms BGT.Gap.Power.Rotations.Front.Shield.factors
#check BGT.Gap.Power.Rotations.Front.FieldDesign.platform
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.platform
#check BGT.Gap.Power.Rotations.Front.lead_small
#print axioms BGT.Gap.Power.Rotations.Front.lead_small
#check BGT.Gap.Power.Rotations.Front.level_nn
#print axioms BGT.Gap.Power.Rotations.Front.level_nn
#check BGT.Gap.Power.Rotations.Front.level_le
#print axioms BGT.Gap.Power.Rotations.Front.level_le
#check BGT.Gap.Power.Rotations.Front.level_eq
#print axioms BGT.Gap.Power.Rotations.Front.level_eq
#check BGT.Gap.Power.Rotations.Front.dot_mean
#print axioms BGT.Gap.Power.Rotations.Front.dot_mean
#check BGT.Gap.Power.Rotations.Front.score_center
#print axioms BGT.Gap.Power.Rotations.Front.score_center
#check BGT.Gap.Power.Rotations.Front.first_average
#print axioms BGT.Gap.Power.Rotations.Front.first_average
#check BGT.Gap.Power.Rotations.Front.second_average
#print axioms BGT.Gap.Power.Rotations.Front.second_average
#check BGT.Gap.Power.Rotations.Front.carry_flip
#print axioms BGT.Gap.Power.Rotations.Front.carry_flip
#check BGT.Gap.Power.Rotations.Front.forecast_exact
#print axioms BGT.Gap.Power.Rotations.Front.forecast_exact
#check BGT.Gap.Power.Rotations.Front.ratio_sym
#print axioms BGT.Gap.Power.Rotations.Front.ratio_sym
#check BGT.Gap.Power.Rotations.Front.ratio_trace
#print axioms BGT.Gap.Power.Rotations.Front.ratio_trace
#check BGT.Gap.Power.Rotations.Front.max_mark
#print axioms BGT.Gap.Power.Rotations.Front.max_mark
#check BGT.Gap.Power.Rotations.Front.max_pair
#print axioms BGT.Gap.Power.Rotations.Front.max_pair
#check BGT.Gap.Power.Rotations.Front.ratio_eval
#print axioms BGT.Gap.Power.Rotations.Front.ratio_eval
#check BGT.Gap.Power.Rotations.Front.ratio_exact
#print axioms BGT.Gap.Power.Rotations.Front.ratio_exact
#check BGT.Gap.Power.Rotations.Front.middle_algebra
#print axioms BGT.Gap.Power.Rotations.Front.middle_algebra
#check BGT.Gap.Power.Rotations.Front.TraceFactors.lower
#print axioms BGT.Gap.Power.Rotations.Front.TraceFactors.lower
#check BGT.Gap.Power.Rotations.Front.ratio_word
#print axioms BGT.Gap.Power.Rotations.Front.ratio_word
#check BGT.Gap.Power.Rotations.Front.middle_choice
#print axioms BGT.Gap.Power.Rotations.Front.middle_choice
#check BGT.Gap.Power.Rotations.Front.prediction_flat
#print axioms BGT.Gap.Power.Rotations.Front.prediction_flat
#check BGT.Gap.Power.Rotations.Front.predict_round
#print axioms BGT.Gap.Power.Rotations.Front.predict_round
#check BGT.Gap.Power.Rotations.Front.predict_fibre
#print axioms BGT.Gap.Power.Rotations.Front.predict_fibre
#check BGT.Gap.Power.Rotations.Front.forecast_bucket
#print axioms BGT.Gap.Power.Rotations.Front.forecast_bucket
#check BGT.Gap.Power.Rotations.Front.forecast_large
#print axioms BGT.Gap.Power.Rotations.Front.forecast_large
#check BGT.Gap.Power.Rotations.Front.forecast_gain
#print axioms BGT.Gap.Power.Rotations.Front.forecast_gain
#check BGT.Gap.Power.Rotations.Front.within_window
#print axioms BGT.Gap.Power.Rotations.Front.within_window
#check BGT.Gap.Power.Rotations.Front.round_window
#print axioms BGT.Gap.Power.Rotations.Front.round_window
#check BGT.Gap.Power.Rotations.Front.energy_precision
#print axioms BGT.Gap.Power.Rotations.Front.energy_precision
#check BGT.Gap.Power.Rotations.Front.energy_pay
#print axioms BGT.Gap.Power.Rotations.Front.energy_pay
#check BGT.Gap.Power.Rotations.Front.energy_noise
#print axioms BGT.Gap.Power.Rotations.Front.energy_noise
#check BGT.Gap.Power.Rotations.Front.score_values
#print axioms BGT.Gap.Power.Rotations.Front.score_values
#check BGT.Gap.Power.Rotations.Front.ascend_projected
#print axioms BGT.Gap.Power.Rotations.Front.ascend_projected
#check BGT.Gap.Power.Rotations.Front.level_mean
#print axioms BGT.Gap.Power.Rotations.Front.level_mean
#check BGT.Gap.Power.Rotations.Front.level_gap
#print axioms BGT.Gap.Power.Rotations.Front.level_gap
#check BGT.Gap.Power.Rotations.Front.charge_bound
#print axioms BGT.Gap.Power.Rotations.Front.charge_bound
#check BGT.Gap.Power.Rotations.Front.charge_three
#print axioms BGT.Gap.Power.Rotations.Front.charge_three
#check BGT.Gap.Power.Rotations.Front.projected_rounds
#print axioms BGT.Gap.Power.Rotations.Front.projected_rounds
#check BGT.Gap.Power.Rotations.Front.net_recoup
#print axioms BGT.Gap.Power.Rotations.Front.net_recoup
#check BGT.Gap.Power.Rotations.Front.net_reserve
#print axioms BGT.Gap.Power.Rotations.Front.net_reserve
#check BGT.Gap.Power.Rotations.Front.RangePair.cards
#print axioms BGT.Gap.Power.Rotations.Front.RangePair.cards
#check BGT.Gap.Power.Rotations.Front.unpack_size
#print axioms BGT.Gap.Power.Rotations.Front.unpack_size
#check BGT.Gap.Power.Rotations.Front.projected_turn
#print axioms BGT.Gap.Power.Rotations.Front.projected_turn
#check BGT.Gap.Power.Rotations.Front.projected_mean
#print axioms BGT.Gap.Power.Rotations.Front.projected_mean
#check BGT.Gap.Power.Rotations.Front.seed_algebra
#print axioms BGT.Gap.Power.Rotations.Front.seed_algebra
#check BGT.Gap.Power.Rotations.Front.Shield.seed
#print axioms BGT.Gap.Power.Rotations.Front.Shield.seed
#check BGT.Gap.Power.Rotations.Front.rate_long
#print axioms BGT.Gap.Power.Rotations.Front.rate_long
#check BGT.Gap.Power.Rotations.Front.rate_middle
#print axioms BGT.Gap.Power.Rotations.Front.rate_middle
#check BGT.Gap.Power.Rotations.Front.odds_high
#print axioms BGT.Gap.Power.Rotations.Front.odds_high
#check BGT.Gap.Power.Rotations.Front.odds_lower
#print axioms BGT.Gap.Power.Rotations.Front.odds_lower
#check BGT.Gap.Power.Rotations.Front.RangePair.conjugates
#print axioms BGT.Gap.Power.Rotations.Front.RangePair.conjugates
#check BGT.Gap.Power.Rotations.Front.Platform.boost
#print axioms BGT.Gap.Power.Rotations.Front.Platform.boost
#check BGT.Gap.Power.Rotations.Front.Platform.amplify
#print axioms BGT.Gap.Power.Rotations.Front.Platform.amplify
#check BGT.Gap.Power.Rotations.Front.FieldData.gains
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.gains
#check BGT.Gap.Power.Rotations.Front.Amplify.excludes
#print axioms BGT.Gap.Power.Rotations.Front.Amplify.excludes
#check BGT.Gap.Power.Rotations.Front.line_vector
#print axioms BGT.Gap.Power.Rotations.Front.line_vector
#check BGT.Gap.Power.Rotations.Front.outside_subtract
#print axioms BGT.Gap.Power.Rotations.Front.outside_subtract
#check BGT.Gap.Power.Rotations.Front.uniform_scalar
#print axioms BGT.Gap.Power.Rotations.Front.uniform_scalar
#check BGT.Gap.Power.Rotations.Front.frame_right_bound
#print axioms BGT.Gap.Power.Rotations.Front.frame_right_bound
#check BGT.Gap.Power.Rotations.Front.frame_complement
#print axioms BGT.Gap.Power.Rotations.Front.frame_complement
#check BGT.Gap.Power.Rotations.Front.scalar_residual
#print axioms BGT.Gap.Power.Rotations.Front.scalar_residual
#check BGT.Gap.Power.Rotations.Front.external_orthogonal
#print axioms BGT.Gap.Power.Rotations.Front.external_orthogonal
#check BGT.Gap.Power.Rotations.Front.external_le
#print axioms BGT.Gap.Power.Rotations.Front.external_le
#check BGT.Gap.Power.Rotations.Front.relative_offset
#print axioms BGT.Gap.Power.Rotations.Front.relative_offset
#check BGT.Gap.Power.Rotations.Front.external_gap
#print axioms BGT.Gap.Power.Rotations.Front.external_gap
#check BGT.Gap.Power.Rotations.Front.relative_bound
#print axioms BGT.Gap.Power.Rotations.Front.relative_bound
#check BGT.Gap.Power.Rotations.Front.relative_small
#print axioms BGT.Gap.Power.Rotations.Front.relative_small
#check BGT.Gap.Power.Rotations.Front.external_absorb
#print axioms BGT.Gap.Power.Rotations.Front.external_absorb
#check BGT.Gap.Power.Rotations.Front.external_price
#print axioms BGT.Gap.Power.Rotations.Front.external_price
#check BGT.Gap.Power.Rotations.Front.range_turn
#print axioms BGT.Gap.Power.Rotations.Front.range_turn
#check BGT.Gap.Power.Rotations.Front.external_rank
#print axioms BGT.Gap.Power.Rotations.Front.external_rank
#check BGT.Gap.Power.Rotations.Front.FieldDesign.external_comm
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.external_comm
#check BGT.Gap.Power.Rotations.Front.Shield.approx
#print axioms BGT.Gap.Power.Rotations.Front.Shield.approx
#check BGT.Gap.Power.Rotations.Front.LineScalar.plus
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.plus
#check BGT.Gap.Power.Rotations.Front.LineScalar.scale
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.scale
#check BGT.Gap.Power.Rotations.Front.LineScalar.spin
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.spin
#check BGT.Gap.Power.Rotations.Front.LineScalar.times
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.times
#check BGT.Gap.Power.Rotations.Front.LineScalar.power
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.power
#check BGT.Gap.Power.Rotations.Front.LineScalar.blank
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.blank
#check BGT.Gap.Power.Rotations.Front.deviation_zero
#print axioms BGT.Gap.Power.Rotations.Front.deviation_zero
#check BGT.Gap.Power.Rotations.Front.LineScalar.of_complex
#print axioms BGT.Gap.Power.Rotations.Front.LineScalar.of_complex
#check BGT.Gap.Power.Rotations.Front.return_distance
#print axioms BGT.Gap.Power.Rotations.Front.return_distance
#check BGT.Gap.Power.Rotations.Front.contract_powers
#print axioms BGT.Gap.Power.Rotations.Front.contract_powers
#check BGT.Gap.Power.Rotations.Front.powers_near
#print axioms BGT.Gap.Power.Rotations.Front.powers_near
#check BGT.Gap.Power.Rotations.Front.powers_frame
#print axioms BGT.Gap.Power.Rotations.Front.powers_frame
#check BGT.Gap.Power.Rotations.Front.return_price
#print axioms BGT.Gap.Power.Rotations.Front.return_price
#check BGT.Gap.Power.Rotations.Front.Platform.flat
#print axioms BGT.Gap.Power.Rotations.Front.Platform.flat
#check BGT.Gap.Power.Rotations.Front.detect_first
#print axioms BGT.Gap.Power.Rotations.Front.detect_first
#check BGT.Gap.Power.Rotations.Front.detect_matrix
#print axioms BGT.Gap.Power.Rotations.Front.detect_matrix
#check BGT.Gap.Power.Rotations.Front.detect_rank
#print axioms BGT.Gap.Power.Rotations.Front.detect_rank
#check BGT.Gap.Power.Rotations.Front.detect_card
#print axioms BGT.Gap.Power.Rotations.Front.detect_card
#check BGT.Gap.Power.Rotations.Front.detect_decay
#print axioms BGT.Gap.Power.Rotations.Front.detect_decay
#check BGT.Gap.Power.Rotations.Front.detect_scale
#print axioms BGT.Gap.Power.Rotations.Front.detect_scale
#check BGT.Gap.Power.Rotations.Front.detect_resonant
#print axioms BGT.Gap.Power.Rotations.Front.detect_resonant
#check BGT.Gap.Power.Rotations.Front.rebase_inv
#print axioms BGT.Gap.Power.Rotations.Front.rebase_inv
#check BGT.Gap.Power.Rotations.Front.detect_pair
#print axioms BGT.Gap.Power.Rotations.Front.detect_pair
#check BGT.Gap.Power.Rotations.Front.detect_hit
#print axioms BGT.Gap.Power.Rotations.Front.detect_hit
#check BGT.Gap.Power.Rotations.Front.return_net
#print axioms BGT.Gap.Power.Rotations.Front.return_net
#check BGT.Gap.Power.Rotations.Front.return_metric
#print axioms BGT.Gap.Power.Rotations.Front.return_metric
#check BGT.Gap.Power.Rotations.Front.return_cap
#print axioms BGT.Gap.Power.Rotations.Front.return_cap
#check BGT.Gap.Power.Rotations.Front.FamilyRules.restrict
#print axioms BGT.Gap.Power.Rotations.Front.FamilyRules.restrict
#check BGT.Gap.Power.Rotations.Front.FamilyRules.thin
#print axioms BGT.Gap.Power.Rotations.Front.FamilyRules.thin
#check BGT.Gap.Power.Rotations.Front.move_index
#print axioms BGT.Gap.Power.Rotations.Front.move_index
#check BGT.Gap.Power.Rotations.Front.range_pair
#print axioms BGT.Gap.Power.Rotations.Front.range_pair
#check BGT.Gap.Power.Rotations.Front.Platform.mid
#print axioms BGT.Gap.Power.Rotations.Front.Platform.mid
#check BGT.Gap.Power.Rotations.Front.Platform.rules
#print axioms BGT.Gap.Power.Rotations.Front.Platform.rules
#check BGT.Gap.Power.Rotations.Front.scaled_factor
#print axioms BGT.Gap.Power.Rotations.Front.scaled_factor
#check BGT.Gap.Power.Rotations.Front.scaled_unit
#print axioms BGT.Gap.Power.Rotations.Front.scaled_unit
#check BGT.Gap.Power.Rotations.Front.scaled_dot
#print axioms BGT.Gap.Power.Rotations.Front.scaled_dot
#check BGT.Gap.Power.Rotations.Front.scaled_pair
#print axioms BGT.Gap.Power.Rotations.Front.scaled_pair
#check BGT.Gap.Power.Rotations.Front.scaled_square
#print axioms BGT.Gap.Power.Rotations.Front.scaled_square
#check BGT.Gap.Power.Rotations.Front.scaled_mean
#print axioms BGT.Gap.Power.Rotations.Front.scaled_mean
#check BGT.Gap.Power.Rotations.Front.projected_mass
#print axioms BGT.Gap.Power.Rotations.Front.projected_mass
#check BGT.Gap.Power.Rotations.Front.start_count
#print axioms BGT.Gap.Power.Rotations.Front.start_count
#check BGT.Gap.Power.Rotations.Front.FamilyRules.start
#print axioms BGT.Gap.Power.Rotations.Front.FamilyRules.start
#check BGT.Gap.Power.Rotations.Front.projected_clique
#print axioms BGT.Gap.Power.Rotations.Front.projected_clique
#check BGT.Gap.Power.Rotations.Front.FamilyRules.more
#print axioms BGT.Gap.Power.Rotations.Front.FamilyRules.more
#check BGT.Gap.Power.Rotations.Front.clique_bill
#print axioms BGT.Gap.Power.Rotations.Front.clique_bill
#check BGT.Gap.Power.Rotations.Front.clique_cost
#print axioms BGT.Gap.Power.Rotations.Front.clique_cost
#check BGT.Gap.Power.Rotations.Front.Platform.signal
#print axioms BGT.Gap.Power.Rotations.Front.Platform.signal
#check BGT.Gap.Power.Rotations.Front.Platform.repeat_signal
#print axioms BGT.Gap.Power.Rotations.Front.Platform.repeat_signal
#check BGT.Gap.Power.Rotations.Front.Platform.retain
#print axioms BGT.Gap.Power.Rotations.Front.Platform.retain
#check BGT.Gap.Power.Rotations.Front.RangePair.kept
#print axioms BGT.Gap.Power.Rotations.Front.RangePair.kept
#check BGT.Gap.Power.Rotations.Front.Platform.advance
#print axioms BGT.Gap.Power.Rotations.Front.Platform.advance
#check BGT.Gap.Power.Rotations.Front.FieldData.selection
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.selection
#check BGT.Gap.Power.Rotations.Front.light_six
#print axioms BGT.Gap.Power.Rotations.Front.light_six
#check BGT.Gap.Power.Rotations.Front.light_complement
#print axioms BGT.Gap.Power.Rotations.Front.light_complement
#check BGT.Gap.Power.Rotations.Front.order_small
#print axioms BGT.Gap.Power.Rotations.Front.order_small
#check BGT.Gap.Power.Rotations.Front.order_bound
#print axioms BGT.Gap.Power.Rotations.Front.order_bound
#check BGT.Gap.Power.Rotations.Front.strength_unit
#print axioms BGT.Gap.Power.Rotations.Front.strength_unit
#check BGT.Gap.Power.Rotations.Front.power_progression
#print axioms BGT.Gap.Power.Rotations.Front.power_progression
#check BGT.Gap.Power.Rotations.Front.power_inside
#print axioms BGT.Gap.Power.Rotations.Front.power_inside
#check BGT.Gap.Power.Rotations.Front.HighLaw.step
#print axioms BGT.Gap.Power.Rotations.Front.HighLaw.step
#check BGT.Gap.Power.Rotations.Front.power_base
#print axioms BGT.Gap.Power.Rotations.Front.power_base
#check BGT.Gap.Power.Rotations.Front.power_choice
#print axioms BGT.Gap.Power.Rotations.Front.power_choice
#check BGT.Gap.Power.Rotations.Front.GoodPower.strengths
#print axioms BGT.Gap.Power.Rotations.Front.GoodPower.strengths
#check BGT.Gap.Power.Rotations.Front.GoodPower.sum
#print axioms BGT.Gap.Power.Rotations.Front.GoodPower.sum
#check BGT.Gap.Power.Rotations.Front.shifted_total
#print axioms BGT.Gap.Power.Rotations.Front.shifted_total
#check BGT.Gap.Power.Rotations.Front.shifted_light
#print axioms BGT.Gap.Power.Rotations.Front.shifted_light
#check BGT.Gap.Power.Rotations.Front.Signal.balance
#print axioms BGT.Gap.Power.Rotations.Front.Signal.balance
#check BGT.Gap.Power.Rotations.Front.Signal.grow
#print axioms BGT.Gap.Power.Rotations.Front.Signal.grow
#check BGT.Gap.Power.Rotations.Front.Advance.output
#print axioms BGT.Gap.Power.Rotations.Front.Advance.output
#check BGT.Gap.Power.Rotations.Front.trace_min
#print axioms BGT.Gap.Power.Rotations.Front.trace_min
#check BGT.Gap.Power.Rotations.Front.PowerOptions.next
#print axioms BGT.Gap.Power.Rotations.Front.PowerOptions.next
#check BGT.Gap.Power.Rotations.Front.Selection.forbid
#print axioms BGT.Gap.Power.Rotations.Front.Selection.forbid
#check BGT.Gap.Power.Rotations.Front.deficit_limit
#print axioms BGT.Gap.Power.Rotations.Front.deficit_limit
#check BGT.Gap.Power.Rotations.Front.deficit_step
#print axioms BGT.Gap.Power.Rotations.Front.deficit_step
#check BGT.Gap.Power.Rotations.Front.deficit_base
#print axioms BGT.Gap.Power.Rotations.Front.deficit_base
#check BGT.Gap.Power.Rotations.Front.SquareStep.descend
#print axioms BGT.Gap.Power.Rotations.Front.SquareStep.descend
#check BGT.Gap.Power.Rotations.Front.Shield.strong
#print axioms BGT.Gap.Power.Rotations.Front.Shield.strong
#check BGT.Gap.Power.Rotations.Front.SquareStep.high
#print axioms BGT.Gap.Power.Rotations.Front.SquareStep.high
#check BGT.Gap.Power.Rotations.Front.FieldData.remaining
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.remaining
#check BGT.Gap.Power.Rotations.Front.fit_floor
#print axioms BGT.Gap.Power.Rotations.Front.fit_floor
#check BGT.Gap.Power.Rotations.Front.fit_ceiling
#print axioms BGT.Gap.Power.Rotations.Front.fit_ceiling
#check BGT.Gap.Power.Rotations.Front.adjust
#print axioms BGT.Gap.Power.Rotations.Front.adjust
#check BGT.Gap.Power.Rotations.Front.Adjusted.huge
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.huge
#check BGT.Gap.Power.Rotations.Front.Adjusted.up
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.up
#check BGT.Gap.Power.Rotations.Front.Adjusted.down
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.down
#check BGT.Gap.Power.Rotations.Front.Adjusted.dim
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.dim
#check BGT.Gap.Power.Rotations.Front.Adjusted.floor_log
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.floor_log
#check BGT.Gap.Power.Rotations.Front.Adjusted.dim_pos
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.dim_pos
#check BGT.Gap.Power.Rotations.Front.Adjusted.top_log
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.top_log
#check BGT.Gap.Power.Rotations.Front.Adjusted.order_low
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.order_low
#check BGT.Gap.Power.Rotations.Front.Adjusted.order_high
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.order_high
#check BGT.Gap.Power.Rotations.Front.Adjusted.fee
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.fee
#check BGT.Gap.Power.Rotations.Front.Adjusted.rank
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.rank
#check BGT.Gap.Power.Rotations.Front.Adjusted.small
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.small
#check BGT.Gap.Power.Rotations.Front.Adjusted.tight
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.tight
#check BGT.Gap.Power.Rotations.Front.FieldDesign.adjusted
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.adjusted
#check BGT.Gap.Power.Rotations.Front.FieldDesign.diffs
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.diffs
#check BGT.Gap.Power.Rotations.Front.FieldDesign.short_rows
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.short_rows
#check BGT.Gap.Power.Rotations.Front.read_short
#print axioms BGT.Gap.Power.Rotations.Front.read_short
#check BGT.Gap.Power.Rotations.Front.square_rows
#print axioms BGT.Gap.Power.Rotations.Front.square_rows
#check BGT.Gap.Power.Rotations.Front.range_comm
#print axioms BGT.Gap.Power.Rotations.Front.range_comm
#check BGT.Gap.Power.Rotations.Front.FieldDesign.square
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.square
#check BGT.Gap.Power.Rotations.Front.FieldData.spread_remaining
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.spread_remaining
#check Growth.Sieve.RealBlocks.Motion.from_blocks
#print axioms Growth.Sieve.RealBlocks.Motion.from_blocks
#check BGT.Gap.Power.Rotations.Front.WaveGrid.size
#print axioms BGT.Gap.Power.Rotations.Front.WaveGrid.size
#check BGT.Gap.Power.Rotations.Front.WaveGrid.unit
#print axioms BGT.Gap.Power.Rotations.Front.WaveGrid.unit
#check BGT.Gap.Power.Rotations.Front.WaveGrid.total
#print axioms BGT.Gap.Power.Rotations.Front.WaveGrid.total
#check BGT.Gap.Power.Rotations.Front.signal_short
#print axioms BGT.Gap.Power.Rotations.Front.signal_short
#check BGT.Gap.Power.Rotations.Front.wave_bounds
#print axioms BGT.Gap.Power.Rotations.Front.wave_bounds
#check BGT.Gap.Power.Rotations.Front.wave_step
#print axioms BGT.Gap.Power.Rotations.Front.wave_step
#check BGT.Gap.Power.Rotations.Front.wave_cost
#print axioms BGT.Gap.Power.Rotations.Front.wave_cost
#check BGT.Gap.Power.Rotations.Front.WaveGrid.fees
#print axioms BGT.Gap.Power.Rotations.Front.WaveGrid.fees
#check BGT.Gap.Power.Rotations.Front.WaveGrid.energy
#print axioms BGT.Gap.Power.Rotations.Front.WaveGrid.energy
#check BGT.Gap.Power.Rotations.Front.WaveGrid.large
#print axioms BGT.Gap.Power.Rotations.Front.WaveGrid.large
#check BGT.Gap.Power.Rotations.Front.wave_focus
#print axioms BGT.Gap.Power.Rotations.Front.wave_focus
#check BGT.Gap.Power.Rotations.Front.shadow_zero
#print axioms BGT.Gap.Power.Rotations.Front.shadow_zero
#check BGT.Gap.Power.Rotations.Front.shadow_realTr
#print axioms BGT.Gap.Power.Rotations.Front.shadow_realTr
#check BGT.Gap.Power.Rotations.Front.band_exact
#print axioms BGT.Gap.Power.Rotations.Front.band_exact
#check BGT.Gap.Power.Rotations.Front.size_band
#print axioms BGT.Gap.Power.Rotations.Front.size_band
#check BGT.Gap.Power.Rotations.Front.alive_band
#print axioms BGT.Gap.Power.Rotations.Front.alive_band
#check BGT.Gap.Power.Rotations.Front.band_moment
#print axioms BGT.Gap.Power.Rotations.Front.band_moment
#check BGT.Gap.Power.Rotations.Front.band_entry
#print axioms BGT.Gap.Power.Rotations.Front.band_entry
#check BGT.Gap.Power.Rotations.Front.band_self_mass
#print axioms BGT.Gap.Power.Rotations.Front.band_self_mass
#check BGT.Gap.Power.Rotations.Front.band_trace_total
#print axioms BGT.Gap.Power.Rotations.Front.band_trace_total
#check BGT.Gap.Power.Rotations.Front.band_large
#print axioms BGT.Gap.Power.Rotations.Front.band_large
#check BGT.Gap.Power.Rotations.Front.wave_sum
#print axioms BGT.Gap.Power.Rotations.Front.wave_sum
#check BGT.Gap.Power.Rotations.Front.band_average
#print axioms BGT.Gap.Power.Rotations.Front.band_average
#check BGT.Gap.Power.Rotations.Front.band_nonnegative
#print axioms BGT.Gap.Power.Rotations.Front.band_nonnegative
#check BGT.Gap.Power.Rotations.Front.band_focus
#print axioms BGT.Gap.Power.Rotations.Front.band_focus
#check BGT.Gap.Power.Rotations.Front.peak_mass
#print axioms BGT.Gap.Power.Rotations.Front.peak_mass
#check BGT.Gap.Power.Rotations.Front.wave_room
#print axioms BGT.Gap.Power.Rotations.Front.wave_room
#check BGT.Gap.Power.Rotations.Front.grid_fees
#print axioms BGT.Gap.Power.Rotations.Front.grid_fees
#check BGT.Gap.Power.Rotations.Front.low_loss
#print axioms BGT.Gap.Power.Rotations.Front.low_loss
#check BGT.Gap.Power.Rotations.Front.WaveGrid.light
#print axioms BGT.Gap.Power.Rotations.Front.WaveGrid.light
#check BGT.Gap.Power.Rotations.Front.grid_mixed
#print axioms BGT.Gap.Power.Rotations.Front.grid_mixed
#check BGT.Gap.Power.Rotations.Front.grid_light
#print axioms BGT.Gap.Power.Rotations.Front.grid_light
#check BGT.Gap.Power.Rotations.Front.arc_bill
#print axioms BGT.Gap.Power.Rotations.Front.arc_bill
#check BGT.Gap.Power.Rotations.Front.arc_light
#print axioms BGT.Gap.Power.Rotations.Front.arc_light
#check BGT.Gap.Power.Rotations.Front.Adjusted.window
#print axioms BGT.Gap.Power.Rotations.Front.Adjusted.window
#check BGT.Gap.Power.Rotations.Front.FieldDesign.long_rows
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.long_rows
#check BGT.Gap.Power.Rotations.Front.row_price
#print axioms BGT.Gap.Power.Rotations.Front.row_price
#check BGT.Gap.Power.Rotations.Front.thin_price
#print axioms BGT.Gap.Power.Rotations.Front.thin_price
#check BGT.Gap.Power.Rotations.Front.long_light
#print axioms BGT.Gap.Power.Rotations.Front.long_light
#check BGT.Gap.Power.Rotations.Front.FieldDesign.arc
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.arc
#check BGT.Gap.Power.Rotations.Front.comm_dot
#print axioms BGT.Gap.Power.Rotations.Front.comm_dot
#check BGT.Gap.Power.Rotations.Front.comm_one
#print axioms BGT.Gap.Power.Rotations.Front.comm_one
#check BGT.Gap.Power.Rotations.Front.comm_close
#print axioms BGT.Gap.Power.Rotations.Front.comm_close
#check BGT.Gap.Power.Rotations.Front.comm_center
#print axioms BGT.Gap.Power.Rotations.Front.comm_center
#check BGT.Gap.Power.Rotations.Front.comm_square
#print axioms BGT.Gap.Power.Rotations.Front.comm_square
#check BGT.Gap.Power.Rotations.Front.comm_gain
#print axioms BGT.Gap.Power.Rotations.Front.comm_gain
#check BGT.Gap.Power.Rotations.Front.comm_atom
#print axioms BGT.Gap.Power.Rotations.Front.comm_atom
#check BGT.Gap.Power.Rotations.Front.FieldDesign.spreads
#print axioms BGT.Gap.Power.Rotations.Front.FieldDesign.spreads
#check BGT.Gap.Power.Rotations.Front.FieldData.false_of_prior
#print axioms BGT.Gap.Power.Rotations.Front.FieldData.false_of_prior
#check BGT.Gap.Power.Rotations.Front.packing_of_prior
#print axioms BGT.Gap.Power.Rotations.Front.packing_of_prior
#check BGT.Gap.Power.Rotations.Front.packing_above
#print axioms BGT.Gap.Power.Rotations.Front.packing_above
#check BGT.Gap.Power.Rotations.Front.index_square
#print axioms BGT.Gap.Power.Rotations.Front.index_square
#check BGT.Gap.Power.Rotations.Front.poly_at
#print axioms BGT.Gap.Power.Rotations.Front.poly_at
#check BGT.Gap.Power.Rotations.Front.probe_explicit
#print axioms BGT.Gap.Power.Rotations.Front.probe_explicit
#check BGT.Gap.Power.Rotations.Front.earlier_exact
#print axioms BGT.Gap.Power.Rotations.Front.earlier_exact
#check BGT.Gap.Power.Rotations.Front.prior_exact
#print axioms BGT.Gap.Power.Rotations.Front.prior_exact
#check BGT.Gap.Power.Rotations.Front.packing_unconditional
#print axioms BGT.Gap.Power.Rotations.Front.packing_unconditional
#check BGT.Gap.Power.prior_packing
#print axioms BGT.Gap.Power.prior_packing
#check BGT.Gap.Power.priorParam_large
#print axioms BGT.Gap.Power.priorParam_large
#check BGT.Gap.Power.packing_entry
#print axioms BGT.Gap.Power.packing_entry
#check BGT.Gap.Power.endpoint_above_three
#print axioms BGT.Gap.Power.endpoint_above_three
#check BGT.Gap.Power.Fractional.cube_bound
#print axioms BGT.Gap.Power.Fractional.cube_bound
#check BGT.Gap.Power.Fractional.cube_step
#print axioms BGT.Gap.Power.Fractional.cube_step
#check BGT.Gap.Power.Fractional.cube_dim
#print axioms BGT.Gap.Power.Fractional.cube_dim
#check BGT.Gap.Power.Fractional.scale_wide
#print axioms BGT.Gap.Power.Fractional.scale_wide
#check BGT.Gap.Power.Fractional.levels_wide
#print axioms BGT.Gap.Power.Fractional.levels_wide
#check BGT.Gap.Power.Fractional.Levels.certificate_wide
#print axioms BGT.Gap.Power.Fractional.Levels.certificate_wide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let files ← (System.FilePath.mk "PowerGap").readDir
  let modules := files.filterMap fun file =>
    match file.fileName.dropSuffix? ".lean" with
    | some stem => some (`PowerGap ++ .mkSimple stem.toString)
    | none => none
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError "Audit missing module {m}"
  let project := env.header.moduleNames.map fun m => modules.contains m
  let mut checked := 0
  for (n, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if project[idx.toNat]! then
        if ci.isAxiom then throwError "Project axiom {n}"
        if ci matches .thmInfo _ then
          checked := checked + 1
        for ax in ← collectAxioms n do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "{n} depends on {ax}"
  if checked < 463500 then throwError "Only {checked} theorems were audited"
  logInfo m!"Checked {checked} theorems in {modules.size} PowerGap modules."
